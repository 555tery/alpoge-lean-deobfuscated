/- Reading edition
Builds a model from field generators with nonzero normalized coordinates and shows regular
determinant forms evaluate into spans of Jacobian determinant products over local
coordinate algebras, proving the tower reduction.
-/

import P.Arithmetic.L.LocalMembershipAndJacobianExpansion

noncomputable section

namespace ArithmeticCore.SearchHeights2

open MvPolynomial Module V.SchemeSetting2

namespace RegularFormsToModelStep

variable {K : Type} [Field K] [CharZero K] {n m : ℕ}

def tripleForm {t : ℕ} (c : Fin t → K) (z : Fin t → Fin m → Fin n → K) : PluriForm2 ℚ K n m :=
  ∑ a, c a • (PiTensorProduct.tprod K fun e => wedgeD2 ℚ n (z a e) : PluriForm2 ℚ K n m)

theorem ev_formSum_eq_sum_det_prod (δ : Basis (Fin n) K (Derivation ℚ K K)) (ev : PluriForm2 ℚ K n m →ₗ[K] K)
    (hRealization : ∀ z : Fin m → Fin n → K, ev (PiTensorProduct.tprod K fun e => wedgeD2 ℚ n (z e)) =
      ∏ e, (Matrix.of fun i j => δ j (z e i)).det)
    {t : ℕ} (c : Fin t → K) (z : Fin t → Fin m → Fin n → K) :
    ev (tripleForm c z) = ∑ a, c a * ∏ e, jacobianDet8 δ (z a e) := by
  simp [tripleForm, map_sum, map_smul, hRealization, jacobianDet8]

theorem exists_sum_prod_jacobian_of_mem_span (δ : Basis (Fin n) K (Derivation ℚ K K)) (O : ValuationSubring K) {y : K}
    (h : y ∈ Submodule.span O {w | ∃ z : Fin m → Fin n → O, w = ∏ e, jacobianDet8 δ fun a => z e a}) :
    ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ O) ∧
      (∀ a e i, z a e i ∈ O) ∧ y = ∑ a, c a * ∏ e, jacobianDet8 δ (z a e) := by
  obtain ⟨t, c, g, hg⟩ := Submodule.mem_span_set'.1 h
  choose traceOrthogonalCenter hzAux using fun a => (g a).2
  refine ⟨t, fun a => c a, fun a e i => traceOrthogonalCenter a e i, fun a => (c a).2, fun a e i => (traceOrthogonalCenter a e i).2, ?_⟩
  rw [← hg]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hzAux a, Algebra.smul_def]
  rfl

open Classical in
def nonzeroHomogeneousCoordinates {N : ℕ} (η : Fin N → K) : Fin (N + 1) → K := Fin.cons 1 fun i => if η i = 0 then 1 else η i

omit [CharZero K] in
theorem restrictCoordinates_ne_zero {N : ℕ} (η : Fin N → K) (b : Fin (N + 1)) : nonzeroHomogeneousCoordinates η b ≠ 0 := by
  refine Fin.cases ?_ (fun i => ?_) b
  · simp [nonzeroHomogeneousCoordinates]
  · by_cases h : η i = 0 <;> simp [nonzeroHomogeneousCoordinates, h]

theorem mem_adjoin_restrictCoordinates {N : ℕ} (η : Fin N → K) (i : Fin N) :
    η i ∈ IntermediateField.adjoin ℚ (Set.range (nonzeroHomogeneousCoordinates η)) := by
  by_cases h : η i = 0
  · rw [h]
    exact zero_mem _
  · exact IntermediateField.subset_adjoin _ _ ⟨i.succ, by simp [nonzeroHomogeneousCoordinates, h]⟩

def modelOfGenerators {N : ℕ} (η : Fin N → K) (hη : IntermediateField.adjoin ℚ (Set.range η) = ⊤) :
    ImportedModel ℚ K where
  M := N
  x := nonzeroHomogeneousCoordinates η
  x_zero := by simp [nonzeroHomogeneousCoordinates]
  x_ne := restrictCoordinates_ne_zero η
  auxProof := by
    rw [eq_top_iff, ← hη, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact mem_adjoin_restrictCoordinates η i

theorem exists_regular_pluriforms_of_span (hRealization : PluriFormEvaluation) (δ : Basis (Fin n) K (Derivation ℚ K K))
    (f : Fin (n + 1) → K) (hreg : ∀ i (O : ValuationSubring K), (∀ q : ℚ, (q : K) ∈ O) →
      f i ∈ Submodule.span O {w | ∃ z : Fin m → Fin n → O, w = ∏ e, jacobianDet8 δ fun a => z e a}) :
    ∃ (ev : PluriForm2 ℚ K n m →ₗ[K] K) (ω : Fin (n + 1) → PluriForm2 ℚ K n m),
      (∀ z : Fin m → Fin n → K, ev (PiTensorProduct.tprod K fun e => wedgeD2 ℚ n (z e)) =
        ∏ e, (Matrix.of fun i j => δ j (z e i)).det) ∧ (∀ i, ev (ω i) = f i) ∧
      ∀ i (O : ValuationSubring K), (∀ a : ℚ, algebraMap ℚ K a ∈ O) →
        IsRegularOn2 ℚ n m (O : Set K) (ω i) := by
  choose t c z hc hz hf using fun i => exists_sum_prod_jacobian_of_mem_span δ ⊤ (hreg i ⊤ fun _ => trivial)
  obtain ⟨ev, hinj, hEval19⟩ := hRealization ℚ K n m δ
  have hω : ∀ i, ev (tripleForm (c i) (z i)) = f i := fun i => (ev_formSum_eq_sum_det_prod δ ev hEval19 _ _).trans (hf i).symm
  refine ⟨ev, fun i => tripleForm (c i) (z i), hEval19, hω, fun i O hO => ?_⟩
  obtain ⟨t', c', z', hc', hz', hf'⟩ :=
    exists_sum_prod_jacobian_of_mem_span δ O (hreg i O fun q => by simpa using hO q)
  exact ⟨t', c', z', hc', hz', hinj ((hω i).trans (hf'.trans (ev_formSum_eq_sum_det_prod δ ev hEval19 c' z').symm))⟩

omit [CharZero K] in
theorem exists_product_coordinates {N M : ℕ} (y : Fin (M + 1) → K) (hy : ∀ b, y b ≠ 0)
    (η : Fin N → K) : ∃ (M' : ℕ) (x : Fin (M' + 1) → K) (e : Fin (M + 1) × Fin (N + 1) → Fin (M' + 1)),
      Function.Surjective e ∧ e (0, 0) = 0 ∧ (∀ b, x b ≠ 0) ∧
        ∀ a d, x (e (a, d)) = y a * nonzeroHomogeneousCoordinates η d := by
  have hcard : (M + 1) * (N + 1) = M * (N + 1) + N + 1 := by ring
  let e : Fin (M + 1) × Fin (N + 1) ≃ Fin (M * (N + 1) + N + 1) :=
    finProdFinEquiv.trans (finCongr hcard)
  refine ⟨M * (N + 1) + N, fun j => y (e.symm j).1 * nonzeroHomogeneousCoordinates η (e.symm j).2, e, e.surjective,
    Fin.ext ?_, fun b => mul_ne_zero (hy _) (restrictCoordinates_ne_zero η _), fun a d => ?_⟩
  · simp [e]
  · simp

theorem exists_det_expansion_of_regular (δ : Basis (Fin n) K (Derivation ℚ K K)) (ev : PluriForm2 ℚ K n m →ₗ[K] K)
    (hEval19 : ∀ z : Fin m → Fin n → K, ev (PiTensorProduct.tprod K fun e => wedgeD2 ℚ n (z e)) =
      ∏ e, (Matrix.of fun i j => δ j (z e i)).det) {S : Set K} {ω : PluriForm2 ℚ K n m}
    (h : IsRegularOn2 ℚ n m S ω) : ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K),
      (∀ a, c a ∈ S) ∧ (∀ a e i, z a e i ∈ S) ∧ ev ω = ∑ a, c a * ∏ e, jacobianDet8 δ (z a e) := by
  obtain ⟨t, c, z, hc, hz, hω⟩ := h
  exact ⟨t, c, z, hc, hz, (congrArg ev hω).trans (ev_formSum_eq_sum_det_prod δ ev hEval19 c z)⟩

def contractPrime2 {A B : Subalgebra ℚ K} (hle : A ≤ B) (q : PrimeSpectrum B) : PrimeSpectrum A :=
  ⟨q.asIdeal.comap (Subalgebra.inclusion hle), inferInstance⟩

theorem isLocalPoint_of_mem_localRing (Y : ImportedModel ℚ K) (b₁ : Fin (Y.M + 1)) {B : Subalgebra ℚ K}
    (hle : Y.chart2 b₁ ≤ B) (q : PrimeSpectrum B) {y : K}
    (hy : y ∈ Y.localRing2 b₁ (contractPrime2 hle q)) : IsRegularAt3 B q y := by
  obtain ⟨s, hs, hsy⟩ := hy
  exact ⟨Subalgebra.inclusion hle s, hs, hle hsy⟩

theorem ev_mem_span_det_products (δ : Basis (Fin n) K (Derivation ℚ K K)) (ev : PluriForm2 ℚ K n m →ₗ[K] K)
    (hEval19 : ∀ z : Fin m → Fin n → K, ev (PiTensorProduct.tprod K fun e => wedgeD2 ℚ n (z e)) =
      ∏ e, (Matrix.of fun i j => δ j (z e i)).det) (Y : ImportedModel ℚ K) (ω : PluriForm2 ℚ K n m)
    (hY : ∀ b (q : PrimeSpectrum (Y.chart2 b)), IsRegularOn2 ℚ n m (Y.localRing2 b q) ω)
    {M : ℕ} (x : Fin (M + 1) → K) (b : Fin (M + 1)) (b₁ : Fin (Y.M + 1))
    (hle : Y.chart2 b₁ ≤ Algebra.adjoin ℚ (Set.range fun j => x j / x b)) :
    ev ω ∈ Submodule.span (Algebra.adjoin ℚ (Set.range fun j => x j / x b))
      (Set.range fun I : Fin m → Fin n → Fin (M + 1) => ∏ e, jacobianDet8 δ fun a => x (I e a) / x b) := by
  refine mem_of_forall_isLocalMember _ _ fun q' => ?_
  obtain ⟨t', c', z', hc', hz', hOmega⟩ := exists_det_expansion_of_regular δ ev hEval19 (hY b₁ (contractPrime2 hle q'))
  rw [hOmega]
  exact isLocalMember_sum_det_products δ (fun j => x j / x b) q' c' z'
    (fun a => isLocalPoint_of_mem_localRing Y b₁ hle q' (hc' a))
    fun a e' j => isLocalPoint_of_mem_localRing Y b₁ hle q' (hz' a e' j)

end RegularFormsToModelStep

open RegularFormsToModelStep in
theorem tower_reduction_proof : RegularFormsToModelStep := by
  intro hRealization hCongr3 K _ _ n N δ η hn hη hgen
  obtain ⟨m, f, hind, hreg⟩ := hgen n δ hn
  obtain ⟨ev, ω, hEval19, hω, hVal2⟩ := exists_regular_pluriforms_of_span hRealization δ f hreg
  obtain ⟨Y, hY⟩ := hCongr3 ℚ K n m (n + 1) ω ⟨modelOfGenerators η hη⟩ hVal2
  obtain ⟨M, x, e, he, he0, hNonzero5, hx⟩ := exists_product_coordinates Y.x Y.x_ne η
  refine ⟨M, m, x, f, ?_, hNonzero5, fun i => ?_, hind, fun i b => ?_⟩
  · rw [← he0, hx, Y.x_zero]
    simp [nonzeroHomogeneousCoordinates]
  · by_cases h : η i = 0
    · exact Or.inl h
    · refine Or.inr ⟨e (0, i.succ), ?_⟩
      rw [hx, Y.x_zero]
      simp [nonzeroHomogeneousCoordinates, h]
  · obtain ⟨⟨b₁, d₁⟩, rfl⟩ := he b
    rw [← hω i]
    refine ev_mem_span_det_products δ ev hEval19 Y (ω i) (hY i) x _ b₁ (Algebra.adjoin_le ?_)
    rintro _ ⟨a, rfl⟩
    refine Algebra.subset_adjoin ⟨e (a, d₁), ?_⟩
    show x (e (a, d₁)) / x (e (b₁, d₁)) = Y.x a / Y.x b₁
    rw [hx, hx]
    exact mul_div_mul_right _ _ (restrictCoordinates_ne_zero η d₁)

end ArithmeticCore.SearchHeights2
