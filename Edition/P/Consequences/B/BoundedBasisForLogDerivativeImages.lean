/- Reading edition
Uses dual derivations and bounded polynomial expressions to construct a basis for the
logarithmic derivative image with bounded rational function coordinates.
-/

module
public import P.Consequences.B.BoundedSpecializationAndFrameMonotonicity
public import P.Consequences.L.LogFormRangeAndDerivationBases
public import P.Consequences.E.EvaluationAfterParameterSpecialization
public import P.Vojta.P.PolynomialCoefficientNormEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.FramePeriodReduction
open MvPolynomial ArithmeticCore.V.Vojta

private theorem alg_of_size_int_cast_of_nat_abs_le_two {τ K : Type} [CommRing K] (y : τ → K) (c : ℤ) (hc : c.natAbs ≤ 2) :
    AlgOfSize2 2 y (c : K) := by
  refine ⟨X none - C c, fun h => ?_, (bounded_X _).sub2 (bounded_C c (by simpa using hc)), by simp⟩
  have := congrArg (eval fun _ => c + 1) h
  simp at this

private theorem aeval_int_mem_intermediate_field {σ K : Type} [Field K] [CharZero K] (F : IntermediateField ℚ K) (w : σ → K)
    (hw : ∀ i, w i ∈ F) (P : MvPolynomial σ ℤ) : aeval w P ∈ F := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hw i)

private theorem exists_independent_subset_with_size_bounds {G : ℕ → ℕ} (hG : Size2.HasTranscendenceBound G)
    (hG' : Good G) {κ τ Ω₁ : Type} [Fintype κ]
    [Fintype τ] [Field Ω₁] [CharZero Ω₁] (u : κ → Ω₁) {y : τ → Ω₁} (hy : AlgebraicIndependent ℚ y) {m : ℕ}
    (hcard : Fintype.card κ + Fintype.card τ ≤ m) (hsize : ∀ j, AlgOfSize2 m y (u j)) :
    ∃ T₀ : Finset κ, AlgebraicIndependent ℚ (fun t : T₀ => u t) ∧
      (∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => u t)) (u j)) ∧
      ∀ j, AlgOfSize2 (G m) (fun t : T₀ => u t) (u j) := by
  classical
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun T : Finset κ => AlgebraicIndepOn ℚ u (T : Set κ))
    Finset.card ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [Finset.coe_empty]; exact algebraicIndependent_empty_type⟩⟩
  have hTi : AlgebraicIndepOn ℚ u (T : Set κ) := (Finset.mem_filter.1 hT).2
  have halg : ∀ j ∉ T, IsAlgebraic (Algebra.adjoin ℚ (Set.range fun t : T => u t)) (u j) := by
    intro j hj
    by_contra hStepError
    have hInsert : AlgebraicIndepOn ℚ u (insert j (T : Set κ)) := hTi.insert (by rwa [Set.image_eq_range])
    have := hmax (insert j T) (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hInsert⟩)
    rw [Finset.card_insert_of_notMem hj] at this
    omega
  refine ⟨T, hTi, fun j => ?_, fun j => ?_⟩
  · by_cases hj : j ∈ T
    · exact isAlgebraic_algebraMap
        (⟨u j, IntermediateField.subset_adjoin ℚ _ ⟨⟨j, hj⟩, rfl⟩⟩ :
          IntermediateField.adjoin ℚ (Set.range fun t : T => u t))
    · exact (halg j hj).tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ _)
  · by_cases hj : j ∈ T
    · refine ⟨X none - X (some ⟨j, hj⟩), sub_ne_zero.2 fun h => by simpa using X_injective h, ?_, by simp⟩
      exact ((bounded_X _).sub2 (bounded_X _)).mono (hG'.add_two_le_growth m |>.trans' (by omega))
    · refine hG { K := Ω₁, τ := τ, y := y, indep := hy } m (Option T) _
        ⟨show Fintype.card τ ≤ m by omega, ?_, fun o => ?_⟩ fun hind => ?_
      · have h2 : T ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ T, fun h => hj (h ▸ Finset.mem_univ j)⟩
        have := Finset.card_lt_card h2
        rw [Finset.card_univ] at this
        simp only [Fintype.card_option, Fintype.card_coe]
        omega
      · rcases o with _ | t
        · exact hsize j
        · exact hsize t
      · exact (AlgebraicIndependent.option_iff.1 hind).2 (halg j hj)

private theorem exists_dual_derivation_preserving_gen (S : ProductCompatibility) {κ Ω₁ : Type} [DecidableEq κ]
    [Field Ω₁] [CharZero Ω₁] [Algebra S.E Ω₁] (u : κ → Ω₁)
    {T₀ : Finset κ} (hind : AlgebraicIndependent ℚ (fun t : T₀ => u t)) (t : T₀) :
    ∃ D : Derivation S.E Ω₁ Ω₁, (∀ t' : T₀, D (u t') = if t = t' then 1 else 0) ∧ ∀ x ∈ gen u, D x ∈ gen u := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have hF : ∀ j, u j ∈ gen u := fun j => IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have hAlgIndep2 : AlgebraicIndependent ℚ (fun t : T₀ => (⟨u t, hF t⟩ : gen u)) :=
    AlgebraicIndependent.of_comp (gen u).val hind
  obtain ⟨D₀, hDAux⟩ := FieldDerivations.exists_derivation_of_independent (K := gen u) hAlgIndep2
    fun t' => if t = t' then (1 : gen u) else 0
  obtain ⟨D, hD⟩ := FieldDerivations.exists_derivation_extension (K := Ω₁) D₀
  have hE : ∀ e : S.E, D (algebraMap S.E Ω₁ e) = 0 := fun e =>
    FieldDerivations.derivation_eq_zero_of_isAlgebraic D (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
  obtain ⟨v, hWitness⟩ := FieldDerivations.exists_derivation_over_of_vanishes D hE
  refine ⟨v, fun t' => ?_, fun x hx => ?_⟩
  · rw [hWitness]
    have h := hD ⟨u t', hF t'⟩
    rw [hDAux] at h
    simp only [IntermediateField.algebraMap_apply] at h
    rw [h]
    split_ifs <;> simp
  · rw [hWitness]
    have h := hD ⟨x, hx⟩
    simp only [IntermediateField.algebraMap_apply] at h
    rw [h]
    exact (D₀ _).2

private theorem finset_sum_smul_derivation_apply2 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type} (s : Finset ι)
    (c : ι → A) (D : ι → Derivation R A A) (x : A) : (∑ t ∈ s, c t • D t) x = ∑ t ∈ s, c t * D t x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]

private theorem derivation_eq_sum_mul_dual_derivation (S : ProductCompatibility) {κ Ω₁ : Type} [DecidableEq κ]
    [Field Ω₁] [CharZero Ω₁] [Algebra S.E Ω₁] (u : κ → Ω₁)
    {T₀ : Finset κ} (halg : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => u t)) (u j))
    (Datum2 : T₀ → Derivation S.E Ω₁ Ω₁) (hDNe : ∀ t t' : T₀, Datum2 t (u t') = if t = t' then 1 else 0)
    (D : Derivation S.E Ω₁ Ω₁) (j : κ) : D (u j) = ∑ t : T₀, D (u t) * Datum2 t (u j) := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have h := FieldDerivations.derivation_zero_of_algebraic_adjoin ((D - ∑ t : T₀, D (u t) • Datum2 t).restrictScalars ℚ)
    (S := Set.range fun t : T₀ => u t) ?_ (halg j)
  · rw [Derivation.coe_restrictScalars, Derivation.sub_apply, finset_sum_smul_derivation_apply2, sub_eq_zero] at h
    exact h
  · rintro _ ⟨t', rfl⟩
    rw [Derivation.coe_restrictScalars, Derivation.sub_apply, finset_sum_smul_derivation_apply2, sub_eq_zero]
    simp [hDNe]

private theorem exists_bounded_log_form_polynomial (S : ProductCompatibility) {g : ℕ} {θ : S.k} (hc : ∀ a b l, Sized2 g θ (S.ω.c a b l))
    (hr : S.r + 1 ≤ g) (hGenusLe : S.ω.g ≤ g) {κ Ω₁ : Type} [Field Ω₁] [Algebra S.k Ω₁] (u : κ → Ω₁) (baseCoord2 : κ)
    (hjTheta : u baseCoord2 = algebraMap S.k Ω₁ θ) {p : ℕ} (lambdaLift : Fin p → Fin S.ω.g → κ) (o : Fin (S.r + 1))
    (sl : Fin (S.r + 1) → κ) (b : Fin p) :
    ∃ P : MvPolynomial (κ ⊕ κ) ℤ, Bounded2 (3 * g + 3) P ∧ ∀ d : κ → Ω₁,
      ∑ a, u (lambdaLift b a) * ∑ l, aeval (fun l => u (sl l)) (S.ω.c a o l) * d (sl l) = aeval (Sum.elim u d) P := by
  classical
  choose q hq hqBound2 using hc
  let f : Option (Fin (S.r + 1)) → κ ⊕ κ := fun o' => o'.elim (Sum.inl baseCoord2) fun l => Sum.inl (sl l)
  refine ⟨∑ a, X (Sum.inl (lambdaLift b a)) * ∑ l, rename f (q a o l) * X (Sum.inr (sl l)), ?_, fun d => ?_⟩
  · have h1 : ∀ a, Bounded2 (1 + (g + 1 + (S.r + 1)))
        (X (Sum.inl (lambdaLift b a)) * ∑ l, rename f (q a o l) * X (Sum.inr (sl l)) : MvPolynomial (κ ⊕ κ) ℤ) := by
      intro a
      have := Bounded2.sum2 Finset.univ (fun l => rename f (q a o l) * X (Sum.inr (sl l)))
        fun l _ => ((hq a o l).rename f).mul (bounded_X _)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact (bounded_X _).mul this
    have := Bounded2.sum2 Finset.univ _ fun a _ => h1 a
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this.mono (by omega)
  · simp only [map_sum, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, aeval_rename]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    rw [← hqBound2 a o l, GeneratedCotangent2.aeval_eq_aeval_specialise θ (q a o l) (Sum.elim u d ∘ f) (by simp [f, hjTheta])]
    rfl

theorem exists_bounded_log_deriv_image_basis {G : ℕ → ℕ} (hG : Good G) (hT : QuantitativeInputs G) (S :
    ProductCompatibility) {g : ℕ} {θ : S.k}
    (hS : S.DataAndLawsOfSize g θ) {Ω₁ : Type} [Field Ω₁] [CharZero Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁]
    [IsScalarTower S.k S.E Ω₁] {κ τ : Type} [Fintype κ] [Fintype τ] (u : κ → Ω₁) (y : τ → Ω₁)
    (hy : AlgebraicIndependent ℚ y) (m : ℕ) (hgm : g ≤ m) (hcard : Fintype.card κ + Fintype.card τ ≤ m)
    (hsize : ∀ j, AlgOfSize2 m y (u j)) (baseCoord2 : κ) (hjTheta : u baseCoord2 = algebraMap S.k Ω₁ θ) {n p : ℕ}
    (lam : Fin p → Fin S.ω.g → S.E) (lambdaLift : Fin p → Fin S.ω.g → κ)
    (hLambdaLift2 : ∀ b a, u (lambdaLift b a) = algebraMap S.E Ω₁ (lam b a)) (o : Fin (S.r + 1))
    (CoordinateFamily : Fin n → S.G.RationalPoint2 Ω₁) (boxCoord : Fin n → Fin (S.r + 1) → κ)
    (hPAux : ∀ i, (CoordinateFamily i).Has2 fun l => u (boxCoord i l)) (ho : ∀ i, S.ω.InChart2 o fun l => u (boxCoord i l)) :
    ∃ (q : ℕ) (e : Fin q → Fin n × Fin p → Ω₁) (hMatrixAux8 : Fin q → Fin n × Fin p),
      (∀ t, e t ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
        ∑ a, lam ib.2 a • S.logDerivative D (CoordinateFamily ib.1) a)) ∧
      (∀ t t', e t (hMatrixAux8 t') = if t = t' then 1 else 0) ∧
      (∀ v ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
        ∑ a, lam ib.2 a • S.logDerivative D (CoordinateFamily ib.1) a), v = ∑ t, v (hMatrixAux8 t) • e t) ∧
      ∀ t ib, ∃ A B : MvPolynomial κ ℤ, Bounded2 (G^[20] m) A ∧ Bounded2 (G^[20] m) B ∧ aeval u B ≠ 0 ∧
        aeval u B * e t ib = aeval u A := by
  classical
  obtain ⟨-, hResult2, hSize5, -, hQuot, -, -, hDerivationAux, -⟩ := hT.1
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨_, hD, -⟩ := hS
  obtain ⟨T₀, hind, halg, hAtomCount2⟩ := exists_independent_subset_with_size_bounds hSize5 hG u hy hcard hsize
  choose Datum2 hDNe hMapMem12 using exists_dual_derivation_preserving_gen S u hind
  have hT₀ : Fintype.card T₀ ≤ m := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T₀).trans (by omega)
  let B : IndependentParameterField := { K := Ω₁, τ := T₀, y := fun t : T₀ => u t, indep := hind }
  set vec : Derivation S.E Ω₁ Ω₁ → Fin n × Fin p → Ω₁ :=
    fun D ib => ∑ a, lam ib.2 a • S.logDerivative D (CoordinateFamily ib.1) a
  have hEntryBound : ∀ D ib, vec D ib = ∑ a, u (lambdaLift ib.2 a) *
      ∑ l, aeval (fun l => u (boxCoord ib.1 l)) (S.ω.c a o l) * D (u (boxCoord ib.1 l)) := by
    intro D ib
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [DifferentialBasisReduction.FiltrationGeometry2.log_derivative_eq_chart_value S (hPAux ib.1) (ho ib.1) D a,
        Algebra.smul_def, hLambdaLift2]
    rfl
  have hComposite : ∀ D, vec D = ∑ t : T₀, D (u t) • vec (Datum2 t) := by
    intro D
    funext ib
    rw [Finset.sum_apply, hEntryBound]
    simp only [Pi.smul_apply, smul_eq_mul, hEntryBound]
    calc ∑ a, u (lambdaLift ib.2 a) * ∑ l, aeval (fun l => u (boxCoord ib.1 l)) (S.ω.c a o l) * D (u (boxCoord ib.1 l))
        = ∑ a, u (lambdaLift ib.2 a) * ∑ l, aeval (fun l => u (boxCoord ib.1 l)) (S.ω.c a o l) *
            ∑ t : T₀, D (u t) * Datum2 t (u (boxCoord ib.1 l)) := by
          refine Finset.sum_congr rfl fun a _ => congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
          rw [derivation_eq_sum_mul_dual_derivation S u halg Datum2 hDNe D]
      _ = _ := by
          simp only [Finset.mul_sum]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hSpan : Submodule.span Ω₁ (Set.range vec) = Submodule.span Ω₁ (Set.range fun t : T₀ => vec (Datum2 t)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.range_subset_iff.2 fun t => ⟨Datum2 t, rfl⟩))
    rintro _ ⟨D, rfl⟩
    rw [hComposite D]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  have huBound : ∀ j, AlgOfSize2 (G (G m)) B.y (u j) := fun j => (hAtomCount2 j).mono (hG.lowerTail _).le
  have hTranslateAlgSize : ∀ (t : T₀) j, AlgOfSize2 (G (G m)) B.y (Datum2 t (u j)) := by
    intro t j
    refine hDerivationAux B (G m) ((Datum2 t).restrictScalars ℚ) (u j) ⟨hT₀.trans (hG.le_growth_iterate 1 m),
        hT₀.trans (hG.le_growth_iterate 1 m),
      fun s => ?_⟩ (hAtomCount2 j)
    have h2 : 2 ≤ G m := (hG.add_two_le_growth m).trans' (by omega)
    change AlgOfSize2 (G m) B.y (Datum2 t (u s))
    rw [hDNe]
    split_ifs
    · exact (by simpa using alg_of_size_int_cast_of_nat_abs_le_two B.y 1 (by norm_num) : AlgOfSize2 2 B.y (1 : Ω₁)).mono h2
    · exact (by simpa using alg_of_size_int_cast_of_nat_abs_le_two B.y 0 (by norm_num) : AlgOfSize2 2 B.y (0 : Ω₁)).mono h2
  have hW : ∀ (t : T₀) ib, vec (Datum2 t) ib ∈ gen u ∧ AlgOfSize2 (G^[3] m) B.y (vec (Datum2 t) ib) := by
    intro t ib
    obtain ⟨P, hP, hPe⟩ := exists_bounded_log_form_polynomial S hD.2.2.2.2.2.2.2 hD.2.2.2.1 hD.2.2.2.2.2.1 u
        baseCoord2 hjTheta lambdaLift o
      (boxCoord ib.1) ib.2
    have hx : vec (Datum2 t) ib = aeval (Sum.elim u fun j => Datum2 t (u j)) P :=
        (hEntryBound (Datum2 t) ib).trans (hPe fun j => Datum2 t (u j))
    have hmem : ∀ j, u j ∈ gen u := fun j => IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
    refine ⟨hx ▸ aeval_int_mem_intermediate_field _ _ (fun i => ?_) P, ?_⟩
    · rcases i with j | j
      · exact hmem j
      · exact hMapMem12 t _ (hmem j)
    · have hPb : Bounded2 (G (G m)) P := hP.mono (by
        have h1 := hG.2 m
        have h2 : (m + 2) ^ 2 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : G m ≤ G (G m) := (hG.lowerTail _).le
        nlinarith)
      rw [hx, Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
      refine (hResult2 B (G (G m)) (κ ⊕ κ)).1 (Sum.elim u fun j => Datum2 t (u j)) _ (fun i => ?_) ⟨P, 1, hPb,
          bounded_one _, by simp, by simp⟩
      rcases i with j | j
      · exact huBound j
      · exact hTranslateAlgSize t j
  let e' : Fin (Fintype.card (Fin n × Fin p)) ≃ Fin n × Fin p := (Fintype.equivFin _).symm
  let W : T₀ → Fin (Fintype.card (Fin n × Fin p)) → Ω₁ := fun t k => vec (Datum2 t) (e' k)
  obtain ⟨q, e, σ, he, hδ, homogeneous_eq_span_variable_pow⟩ := FieldDerivations.exists_coordinate_basis (Submodule.span Ω₁ (Set.range W))
  obtain ⟨-, exists_integer_log_deriv_relation⟩ := DifferentialBasisReduction.pivot_basis_mem_and_alg_of_size hT.1 hG hind
      (m := G^[3] m) (gen u) W
    (hT₀.trans (hG.le_growth_iterate 3 m)) (fun t k => hW t (e' k)) e σ he hδ homogeneous_eq_span_variable_pow
  let IsFormula : (Fin (Fintype.card (Fin n × Fin p)) → Ω₁) →ₗ[Ω₁] (Fin n × Fin p → Ω₁) := LinearMap.funLeft Ω₁ Ω₁ e'.symm
  let ClosedSubgroupAndTorsionBounds : (Fin n × Fin p → Ω₁) →ₗ[Ω₁] (Fin (Fintype.card (Fin n × Fin p)) → Ω₁) := LinearMap.funLeft Ω₁ Ω₁ e'
  have hMapSpanW : (Submodule.span Ω₁ (Set.range W)).map IsFormula = Submodule.span Ω₁ (Set.range vec) := by
    rw [hSpan, Submodule.map_span, ← Set.range_comp]
    congr 2
    funext t ib
    simp [IsFormula, W, LinearMap.funLeft_apply]
  have hMapSpanVec : (Submodule.span Ω₁ (Set.range vec)).map ClosedSubgroupAndTorsionBounds = Submodule.span Ω₁ (Set.range W) := by
    rw [hSpan, Submodule.map_span, ← Set.range_comp]
    rfl
  refine ⟨q, fun s => IsFormula (e s), fun s => e' (σ s), fun s => ?_, fun s s' => ?_, fun v hWitness => ?_, fun s ib => ?_⟩
  · rw [← hMapSpanW]
    exact Submodule.mem_map_of_mem (he s)
  · simpa [IsFormula, LinearMap.funLeft_apply] using hδ s s'
  · have hv' : ClosedSubgroupAndTorsionBounds v ∈ Submodule.span Ω₁ (Set.range W) := hMapSpanVec ▸ Submodule.mem_map_of_mem hWitness
    funext ib
    have := congrFun (homogeneous_eq_span_variable_pow _ hv') (e'.symm ib)
    simpa [ClosedSubgroupAndTorsionBounds, IsFormula, LinearMap.funLeft_apply, Finset.sum_apply] using this
  · obtain ⟨hmem, hs⟩ := exists_integer_log_deriv_relation s (e'.symm ib)
    rw [← Function.iterate_add_apply] at hs
    obtain ⟨A, B', hA, hB, hB0, hAB⟩ := hQuot B (G^[3 + 3] m) κ u _
      ⟨hT₀.trans (hG.le_growth_iterate _ m), (Nat.le_of_add_right_le hcard).trans (hG.le_growth_iterate _ m),
        fun j => (hAtomCount2 j).mono (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl)⟩ hs hmem
    have hb : G (G^[3 + 3] m) ≤ G^[20] m := by
      rw [← Function.iterate_succ_apply' G]
      exact hG.iterate_growth_le_tower (by norm_num) le_rfl
    exact ⟨A, B', hA.mono hb, hB.mono hb, hB0, hAB⟩

end ArithmeticResults.LogCotangent2.FramePeriodReduction
