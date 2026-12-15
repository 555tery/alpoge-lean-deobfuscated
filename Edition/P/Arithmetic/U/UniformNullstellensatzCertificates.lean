/- Reading edition
Encodes ideal membership as a linear system on coefficient matrices, controls it with
bounded minors and rank criteria, and specializes parameters to get uniform degree and
height bounded certificates.
-/

module

public import P.Arithmetic.E.EffectiveNullstellensatzStatements
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.HeightGrowth
open MvPolynomial StatementData ArithmeticCore.V.Vojta
open Fintype (card)

namespace ConstructibleSolvability

section Linear
variable {K m n : Type} [Field K] [Fintype m] [Fintype n]

theorem exists_linearIndependent_comp_of_le_finrank {V : Type} [AddCommGroup V] [Module K V] (v : n → V) {k : ℕ}
    (hk : k ≤ Module.finrank K (Submodule.span K (Set.range v))) :
    ∃ s : Fin k → n, LinearIndependent K (v ∘ s) := by
  obtain ⟨κ', a, ha, hSpanEq, hli⟩ := exists_linearIndependent' K v
  have : Finite κ' := Finite.of_injective a ha
  have : Fintype κ' := Fintype.ofFinite κ'
  rw [← hSpanEq, finrank_span_eq_card hli] at hk
  let e : Fin k ↪ κ' := (Fin.castLEEmb hk).trans (Fintype.equivFin κ').symm.toEmbedding
  exact ⟨a ∘ e, hli.comp e e.injective⟩

omit [Fintype m] in
theorem le_rank_of_det_submatrix_ne_zero (A : Matrix m n K) {k : ℕ} (r : Fin k → m) (s : Fin k → n)
    (h : (A.submatrix r s).det ≠ 0) : k ≤ A.rank := by
  have := A.rank_submatrix_le r s
  rwa [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at this

theorem exists_det_submatrix_ne_zero_of_le_rank (A : Matrix m n K) {k : ℕ} (hk : k ≤ A.rank) :
    ∃ (r : Fin k → m) (s : Fin k → n), (A.submatrix r s).det ≠ 0 := by
  rw [A.rank_eq_finrank_span_cols] at hk
  obtain ⟨s, hs⟩ := exists_linearIndependent_comp_of_le_finrank A.col hk
  have hB : (A.submatrix id s).rank = k := by
    rw [← Matrix.rank_transpose]
    have : LinearIndependent K (Matrix.transpose (A.submatrix id s)).row := hs
    rw [this.rank_matrix, Fintype.card_fin]
  rw [Matrix.rank_eq_finrank_span_row] at hB
  obtain ⟨r, hr⟩ := exists_linearIndependent_comp_of_le_finrank (A.submatrix id s).row hB.ge
  refine ⟨r, s, ?_⟩
  have : LinearIndependent K (A.submatrix r s).row := hr
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp this)).ne_zero

def augmentedMatrix3 {R : Type} {p q : Type} (A : Matrix p q R) (e : p → R) : Matrix p (Option q) R :=
  Matrix.of fun i o => o.elim (e i) (A i)

omit [Fintype m] [Fintype n] in
theorem span_augmentedMatrix_col_eq_insert (A : Matrix m n K) (e : m → K) :
    Submodule.span K (Set.range (augmentedMatrix3 A e).col) = Submodule.span K (insert e (Set.range A.col)) := by
  congr 1
  ext v
  simp only [Set.mem_range, Set.mem_insert_iff, Option.exists]
  exact or_congr eq_comm Iff.rfl

theorem mem_span_col_iff_rank_augmented_le (A : Matrix m n K) (e : m → K) :
    e ∈ Submodule.span K (Set.range A.col) ↔ (augmentedMatrix3 A e).rank ≤ A.rank := by
  rw [Matrix.rank_eq_finrank_span_cols A, Matrix.rank_eq_finrank_span_cols (augmentedMatrix3 A e), span_augmentedMatrix_col_eq_insert]
  constructor
  · intro h
    rw [Submodule.span_insert_eq_span h]
  · intro h
    by_contra he
    have hlt : Submodule.span K (Set.range A.col) < Submodule.span K (insert e (Set.range A.col)) := by
      refine lt_of_le_of_ne (Submodule.span_mono (Set.subset_insert _ _)) fun heq => he ?_
      rw [heq]
      exact Submodule.subset_span (Set.mem_insert _ _)
    exact absurd h (not_le.mpr (Submodule.finrank_lt_finrank_of_lt hlt))

end Linear

section TypeSection
variable {γ : Type}

theorem bounded_mono143 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P P).1 h hP

theorem bounded_det_submatrix {g : ℕ} {p q : Type} (A : Matrix p q (MvPolynomial γ ℤ)) (hA : ∀ i j, Bounded2 g (A i j))
    {k : ℕ} (r : Fin k → p) (s : Fin k → q) : Bounded2 (k * (g + k)) (A.submatrix r s).det := by
  have := (polynomial_bound_properties2 γ (Fin k) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 (A.submatrix r s) fun i j => hA _ _
  simpa using this

theorem aeval_det_submatrix {L : Type} [Field L] (c : γ → L) {p q : Type} (A : Matrix p q (MvPolynomial γ ℤ))
    {k : ℕ} (r : Fin k → p) (s : Fin k → q) :
    aeval c (A.submatrix r s).det = ((A.map (aeval c)).submatrix r s).det := by
  rw [Matrix.submatrix_map]
  exact AlgHom.map_det (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] L) _

theorem augmentedMatrix_map {R S p q : Type} (f : R → S) (A : Matrix p q R) (e : p → R) :
    (augmentedMatrix3 A e).map f = augmentedMatrix3 (A.map f) fun i => f (e i) := by
  ext i o
  cases o <;> rfl

theorem exists_constructible_span_membership {m n : Type} [Fintype m] [Fintype n] (g : ℕ) {Ω : Type} [Field Ω]
    (A : Matrix m n (MvPolynomial γ ℤ)) (e : m → MvPolynomial γ ℤ) (hA : ∀ i j, Bounded2 g (A i j))
    (he : ∀ i, Bounded2 g (e i)) (c : γ → Ω) :
    ∃ (μ : MvPolynomial γ ℤ) (R : Finset (MvPolynomial γ ℤ)), (∃ k ≤ card m + 1, Bounded2 (k * (g + k)) μ) ∧
      aeval c μ ≠ 0 ∧ (∀ r ∈ R, (∃ k ≤ card m + 1, Bounded2 (k * (g + k)) r) ∧ aeval c r = 0) ∧
      ∀ (L : Type) [Field L] (c' : γ → L), aeval c' μ ≠ 0 → (∀ r ∈ R, aeval c' r = 0) →
        ((fun i => aeval c' (e i)) ∈ Submodule.span L (Set.range (A.map (aeval c')).col) ↔
          (fun i => aeval c (e i)) ∈ Submodule.span Ω (Set.range (A.map (aeval c)).col)) := by
  classical
  have hDegreeBound : ∀ i o, Bounded2 g (augmentedMatrix3 A e i o) := fun i o => by cases o <;> simp [augmentedMatrix3, he, hA]
  obtain ⟨j, hj⟩ : ∃ j, (A.map (aeval c)).rank = j := ⟨_, rfl⟩
  have hjm : j ≤ card m := hj ▸ Matrix.rank_le_card_height _
  by_cases hBounds2 : (fun i => aeval c (e i)) ∈ Submodule.span Ω (Set.range (A.map (aeval c)).col)
  · have hRankGe := (mem_span_col_iff_rank_augmented_le _ _).mp hBounds2
    rw [hj] at hRankGe
    obtain ⟨r, s, hrs⟩ := exists_det_submatrix_ne_zero_of_le_rank (A.map (aeval c)) hj.ge
    refine ⟨(A.submatrix r s).det, Finset.univ.image fun project2 : (Fin (j + 1) → m) × (Fin (j + 1) → Option n) =>
      ((augmentedMatrix3 A e).submatrix project2.1 project2.2).det, ⟨j, by omega, bounded_det_submatrix A hA r s⟩,
      by rwa [aeval_det_submatrix], ?_, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, Prod.exists]
      rintro _ r' s' rfl
      refine ⟨⟨j + 1, by omega, bounded_det_submatrix _ hDegreeBound r' s'⟩, ?_⟩
      rw [aeval_det_submatrix, augmentedMatrix_map]
      by_contra h
      have := le_rank_of_det_submatrix_ne_zero _ r' s' h
      omega
    · intro L _ c' hμ hR
      simp only [hBounds2, iff_true]
      rw [mem_span_col_iff_rank_augmented_le]
      rw [aeval_det_submatrix] at hμ
      have h1 := le_rank_of_det_submatrix_ne_zero _ r s hμ
      have h2 : (augmentedMatrix3 (A.map (aeval c')) fun i => aeval c' (e i)).rank < j + 1 := by
        by_contra h
        obtain ⟨r', s', h'⟩ := exists_det_submatrix_ne_zero_of_le_rank _ (not_lt.mp h)
        apply h'
        rw [← augmentedMatrix_map, ← aeval_det_submatrix]
        exact hR _ (Finset.mem_image.mpr ⟨(r', s'), Finset.mem_univ _, rfl⟩)
      omega
  · have hRankGe : j + 1 ≤ (augmentedMatrix3 (A.map (aeval c)) fun i => aeval c (e i)).rank := by
      rw [mem_span_col_iff_rank_augmented_le, hj] at hBounds2
      omega
    obtain ⟨r, s, hrs⟩ := exists_det_submatrix_ne_zero_of_le_rank _ hRankGe
    refine ⟨((augmentedMatrix3 A e).submatrix r s).det, Finset.univ.image fun project2 : (Fin (j + 1) → m) × (Fin (j + 1) → n) =>
      (A.submatrix project2.1 project2.2).det, ⟨j + 1, by omega, bounded_det_submatrix _ hDegreeBound r s⟩,
      by rwa [aeval_det_submatrix, augmentedMatrix_map], ?_, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, Prod.exists]
      rintro _ r' s' rfl
      refine ⟨⟨j + 1, by omega, bounded_det_submatrix _ hA r' s'⟩, ?_⟩
      rw [aeval_det_submatrix]
      by_contra h
      have := le_rank_of_det_submatrix_ne_zero _ r' s' h
      omega
    · intro L _ c' hμ hR
      simp only [hBounds2, iff_false]
      rw [mem_span_col_iff_rank_augmented_le]
      rw [aeval_det_submatrix, augmentedMatrix_map] at hμ
      have h1 := le_rank_of_det_submatrix_ne_zero _ r s hμ
      have h2 : (A.map (aeval c')).rank < j + 1 := by
        by_contra h
        obtain ⟨r', s', h'⟩ := exists_det_submatrix_ne_zero_of_le_rank _ (not_lt.mp h)
        apply h'
        rw [← aeval_det_submatrix]
        exact hR _ (Finset.mem_image.mpr ⟨(r', s'), Finset.mem_univ _, rfl⟩)
      omega

end TypeSection

section FintypeSection
variable {ι κ : Type} [Fintype ι]

def finToFinsupp {b : ℕ} (a : ι → Fin b) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun l => (a l : ℕ)

@[simp] theorem finToFinsupp_apply {b : ℕ} (a : ι → Fin b) (l : ι) : finToFinsupp a l = a l := by
  simp [finToFinsupp]

theorem finToFinsupp_injective {b : ℕ} : Function.Injective (finToFinsupp : (ι → Fin b) → ι →₀ ℕ) := by
  intro a a' h
  funext l
  exact Fin.ext (by simpa using DFunLike.congr_fun h l)

theorem exists_finToFinsupp_eq {b : ℕ} (s : ι →₀ ℕ) (hs : ∀ l, s l < b) : ∃ a : ι → Fin b, finToFinsupp a = s :=
  ⟨fun l => ⟨s l, hs l⟩, by ext l; simp⟩

def multiplicationCoeffMatrix {S : Type} [CommSemiring S] (N D : ℕ) (P : κ → MvPolynomial ι S) :
    Matrix (ι → Fin (D + 1)) (κ × (ι → Fin (N + 1))) S :=
  Matrix.of fun β ia => (monomial (finToFinsupp ia.2) 1 * P ia.1).coeff (finToFinsupp β)

def oneCoeffVector (S : Type) [CommSemiring S] (D : ℕ) : (ι → Fin (D + 1)) → S :=
  fun β => (1 : MvPolynomial ι S).coeff (finToFinsupp β)

theorem coeffMatrix_map {S T : Type} [CommSemiring S] [CommSemiring T] (f : S →+* T) (N D : ℕ)
    (P : κ → MvPolynomial ι S) : (multiplicationCoeffMatrix N D P).map f = multiplicationCoeffMatrix N D fun i => map f (P i) := by
  ext β ia
  rw [Matrix.map_apply, multiplicationCoeffMatrix, multiplicationCoeffMatrix, Matrix.of_apply, Matrix.of_apply, ← coeff_map, map_mul,
    map_monomial, map_one]

theorem map_oneCoeffVector {S T : Type} [CommSemiring S] [CommSemiring T] (f : S →+* T) (D : ℕ) (β : ι → Fin (D + 1)) :
    f (oneCoeffVector S D β) = oneCoeffVector T D β := by
  rw [oneCoeffVector, oneCoeffVector, ← coeff_map, map_one]

def combinationPoly [DecidableEq ι] {K : Type} [CommSemiring K] {N : ℕ} (x : κ × (ι → Fin (N + 1)) → K) (i : κ) : MvPolynomial ι K :=
  ∑ α, monomial (finToFinsupp α) (x (i, α))

theorem mulVec_coeffMatrix_eq_coeff [DecidableEq ι] [Fintype κ] {K : Type} [CommRing K] {N D : ℕ} (P : κ → MvPolynomial ι K)
    (x : κ × (ι → Fin (N + 1)) → K) (β : ι → Fin (D + 1)) :
    (multiplicationCoeffMatrix N D P).mulVec x β = (∑ i, combinationPoly x i * P i).coeff (finToFinsupp β) := by
  simp only [Matrix.mulVec, dotProduct, multiplicationCoeffMatrix, Matrix.of_apply, combinationPoly, Fintype.sum_prod_type,
    Finset.sum_mul, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
  rw [coeff_monomial_mul', coeff_monomial_mul']
  split_ifs <;> ring

theorem coeff_monomial_mul_eq_zero_of_large {K : Type} [CommSemiring K] {N g : ℕ} {P : MvPolynomial ι K}
    (hP : P.totalDegree ≤ g) (α : ι → Fin (N + 1)) (r : K) {s : ι →₀ ℕ} {l : ι} (hl : N + g < s l) :
    (monomial (finToFinsupp α) r * P).coeff s = 0 := by
  rw [coeff_monomial_mul']
  split_ifs with h
  · have : P.coeff (s - finToFinsupp α) = 0 := by
      by_contra hNonzero
      have hd := (Finsupp.le_degree l (s - finToFinsupp α)).trans
        ((le_totalDegree (mem_support_iff.mpr hNonzero)).trans hP)
      have := (α l).isLt
      rw [Finsupp.tsub_apply, finToFinsupp_apply] at hd
      omega
    rw [this, mul_zero]
  · rfl

theorem sum_combination_eq_one_of_mulVec [DecidableEq ι] [Fintype κ] {K : Type} [CommRing K] {N g : ℕ} (P : κ → MvPolynomial ι K)
    (hP : ∀ i, (P i).totalDegree ≤ g) (x : κ × (ι → Fin (N + 1)) → K)
    (hx : (multiplicationCoeffMatrix N (N + g) P).mulVec x = oneCoeffVector K (N + g)) : ∑ i, combinationPoly x i * P i = 1 := by
  ext s
  by_cases hs : ∀ l, s l < N + g + 1
  · obtain ⟨β, rfl⟩ := exists_finToFinsupp_eq s hs
    rw [← mulVec_coeffMatrix_eq_coeff, hx]
    rfl
  · push Not at hs
    obtain ⟨l, hl⟩ := hs
    have hs0 : (0 : ι →₀ ℕ) ≠ s := by
      rintro rfl
      simp at hl
    rw [coeff_one, ite_eq_right hs0]
    simp only [combinationPoly, Finset.sum_mul, coeff_sum]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun α _ => coeff_monomial_mul_eq_zero_of_large (N := N) (hP i) α _ (l := l) (by omega)

theorem combinationPoly_of_coeffs_eq [DecidableEq ι] {K : Type} [CommSemiring K] {N : ℕ} (H : κ → MvPolynomial ι K)
    (hH : ∀ i, (H i).totalDegree ≤ N) (i : κ) :
    combinationPoly (N := N) (fun ia => (H ia.1).coeff (finToFinsupp ia.2)) i = H i := by
  ext s
  simp only [combinationPoly, coeff_sum, coeff_monomial]
  by_cases hs : ∀ l, s l < N + 1
  · obtain ⟨α, rfl⟩ := exists_finToFinsupp_eq s hs
    rw [Finset.sum_eq_single α (fun α' _ h => ite_eq_right fun h' => h (finToFinsupp_injective h'))
      (fun h => absurd (Finset.mem_univ α) h), ite_eq_left rfl]
  · push Not at hs
    obtain ⟨l, hl⟩ := hs
    rw [Finset.sum_eq_zero fun α _ => ite_eq_right ?_]
    · by_contra hNonzero
      have hd := (Finsupp.le_degree l s).trans ((le_totalDegree (mem_support_iff.mpr (Ne.symm hNonzero))).trans (hH i))
      omega
    · rintro rfl
      have := (α l).isLt
      rw [finToFinsupp_apply] at hl
      omega

end FintypeSection

section System
variable {γ ι : Type}

def splitVariables4 (Q : MvPolynomial (γ ⊕ ι) ℤ) : MvPolynomial ι (MvPolynomial γ ℤ) :=
  sumAlgEquiv ℤ ι γ (rename Sum.swap Q)

def specialize5 {L : Type} [CommRing L] (c : γ → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) : MvPolynomial ι L :=
  aeval (Sum.elim (fun v => C (c v)) X) Q

theorem map_split_variables_eq_specialize {L : Type} [CommRing L] (c : γ → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    map (aeval c).toRingHom (splitVariables4 Q) = specialize5 c Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [splitVariables4, specialize5]
  | add p q hp hq => simp only [splitVariables4, specialize5, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [splitVariables4, specialize5, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

theorem eval_specialize_eq_aeval2 {L : Type} [CommRing L] (c : γ → L) (y : ι → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    eval y (specialize5 c Q) = aeval (Sum.elim c y) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [specialize5]
  | add p q hp hq => simp only [specialize5, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [specialize5, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

theorem totalDegree_specialize_le3 {L : Type} [CommRing L] (c : γ → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    (specialize5 c Q).totalDegree ≤ Q.totalDegree := by
  conv_lhs => rw [specialize5, Q.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  calc (s.prod fun v e => Sum.elim (fun v => C (c v)) X v ^ e).totalDegree
      ≤ ∑ v ∈ s.support, (Sum.elim (fun v => C (c v)) (X : ι → MvPolynomial ι L) v ^ s v).totalDegree :=
        totalDegree_finsetProd _ _
    _ ≤ ∑ v ∈ s.support, s v := Finset.sum_le_sum fun v _ => by
        refine (totalDegree_pow _ _).trans ?_
        rcases v with v | v
        · simp
        · rcases subsingleton_or_nontrivial L with hL | hL
          · rw [Subsingleton.elim (Sum.elim (fun v => C (c v)) X (Sum.inr v) : MvPolynomial ι L) 0]
            simp
          · simp
    _ ≤ Q.totalDegree := le_totalDegree hs

end System

section HasCommonZeroAt
variable {γ ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [Fintype ι] [DecidableEq ι] in
theorem bounded_split_variables_coeff {g : ℕ} {Q : MvPolynomial (γ ⊕ ι) ℤ} (hQ : Bounded2 g Q) (a : ι →₀ ℕ) :
    Bounded2 g ((splitVariables4 Q).coeff a) :=
  (polynomial_bound_properties2 ι γ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _
    ((polynomial_bound_properties2 (γ ⊕ ι) (ι ⊕ γ) g g Q 0).2.2.2.2.2.2.2.2.2.1 hQ Sum.swap) a

theorem bezoutDegreeBound_mono {M M' : ℕ} (h : M ≤ M') (g : ℕ) : bezoutDegreeBound M g ≤ bezoutDegreeBound M' g :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

theorem hasCommonZero_iff_mem_span (hMain29 : EffectiveNullstellensatz) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {M g : ℕ}
    (hM : card ι ≤ M) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (hY : ∀ i, (Y i).totalDegree ≤ g) (c : γ → Ω) :
    HasCommonZeroAt Y c ↔ (fun β => aeval c (oneCoeffVector (ι := ι) (MvPolynomial γ ℤ) (bezoutDegreeBound M g + g) β)) ∉
      Submodule.span Ω (Set.range ((multiplicationCoeffMatrix (bezoutDegreeBound M g) (bezoutDegreeBound M g + g)
        fun i => splitVariables4 (Y i)).map (aeval c)).col) := by
  set N := bezoutDegreeBound M g
  set P : κ → MvPolynomial ι Ω := fun i => specialize5 c (Y i) with hPEq
  have hP : ∀ i, (P i).totalDegree ≤ g := fun i => (totalDegree_specialize_le3 c (Y i)).trans (hY i)
  have hMapEq : (multiplicationCoeffMatrix N (N + g) fun i => splitVariables4 (Y i)).map (aeval c) = multiplicationCoeffMatrix N (N + g) P := by
    rw [show (⇑(aeval c) : MvPolynomial γ ℤ → Ω) = ⇑(aeval c).toRingHom from rfl, coeffMatrix_map]
    simp only [map_split_variables_eq_specialize, hPEq]
  have hEvalEq : (fun β => aeval c (oneCoeffVector (ι := ι) (MvPolynomial γ ℤ) (N + g) β)) = oneCoeffVector Ω (N + g) :=
    funext fun β => map_oneCoeffVector (aeval c).toRingHom _ β
  rw [hMapEq, hEvalEq, ← Matrix.range_mulVecLin, LinearMap.mem_range]
  simp only [Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨y, hy⟩ ⟨x, hx⟩
    have h1 := congrArg (eval y) (sum_combination_eq_one_of_mulVec P hP x hx)
    simp [hPEq, eval_specialize_eq_aeval2, hy] at h1
  · intro hx
    by_contra hSolution
    apply hx
    obtain ⟨H, hH, hsum⟩ := hMain29 Ω ι κ g P hP (by
      intro y
      by_contra imported_bound_spec
      push Not at imported_bound_spec
      apply hSolution
      obtain ⟨yBase, hy0⟩ : ∃ yBase : ι → Ω, algebraMap Ω (AlgebraicClosure Ω) ∘ yBase = y := by
        choose yBase hy0 using fun l => IsSepClosed.algebraMap_surjective Ω (AlgebraicClosure Ω) (y l)
        exact ⟨yBase, funext hy0⟩
      have key : ∀ p : MvPolynomial ι Ω, aeval (algebraMap Ω (AlgebraicClosure Ω) ∘ yBase) p =
          algebraMap Ω (AlgebraicClosure Ω) (eval yBase p) := fun p => by
        induction p using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p v hp => simp [hp]
      refine ⟨yBase, fun i => ?_⟩
      have h := imported_bound_spec i
      rw [← hy0, key, map_eq_zero_iff _ (algebraMap Ω (AlgebraicClosure Ω)).injective, hPEq,
        eval_specialize_eq_aeval2] at h
      exact h)
    refine ⟨fun ia => (H ia.1).coeff (finToFinsupp ia.2), funext fun β => ?_⟩
    rw [mulVec_coeffMatrix_eq_coeff]
    have hc : ∀ i, combinationPoly (N := N) (fun ia => (H ia.1).coeff (finToFinsupp ia.2)) i = H i :=
      combinationPoly_of_coeffs_eq H fun i => (hH i).trans (bezoutDegreeBound_mono hM g)
    simp only [hc, hsum]
    rfl

theorem mul_le_certificateBound_sub_one {M g k : ℕ} (hk : k ≤ (bezoutDegreeBound M g + g + 1) ^ M + 1) :
    k * (g + k) ≤ certificateBound M g - 1 := by
  unfold certificateBound
  obtain ⟨B, hB⟩ : ∃ B, B = g + M + 3 := ⟨_, rfl⟩
  rw [← hB]
  have hOneLePow : ∀ e, 1 ≤ B ^ e := fun e => Nat.one_le_pow _ _ (by omega)
  have h1 : bezoutDegreeBound M g + g + 1 ≤ B ^ (M + 4) := by
    have ha : bezoutDegreeBound M g ≤ B ^ (M + 3) := by
      rw [bezoutDegreeBound, pow_succ' B (M + 2)]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    have hb : g + 1 ≤ B ^ (M + 3) := (show g + 1 ≤ B by omega).trans (Nat.le_self_pow (by omega) _)
    calc bezoutDegreeBound M g + g + 1 ≤ 2 * B ^ (M + 3) := by omega
      _ ≤ B * B ^ (M + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = B ^ (M + 4) := (pow_succ' B (M + 3)).symm
  have hS : (bezoutDegreeBound M g + g + 1) ^ M ≤ B ^ ((M + 4) * M) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h1 M
  have hk' : k ≤ B ^ ((M + 4) * M + 1) := by
    rw [pow_succ]
    have := hOneLePow ((M + 4) * M)
    nlinarith
  have hgk : g + k ≤ B ^ ((M + 4) * M + 2) := by
    rw [pow_succ]
    have := hOneLePow ((M + 4) * M + 1)
    nlinarith
  have hProdLe2 : k * (g + k) ≤ B ^ (2 * ((M + 4) * M) + 3) := by
    calc k * (g + k) ≤ B ^ ((M + 4) * M + 1) * B ^ ((M + 4) * M + 2) := Nat.mul_le_mul hk' hgk
      _ = B ^ (2 * ((M + 4) * M) + 3) := by rw [← pow_add]; ring_nf
  have hExpLt : 2 * ((M + 4) * M) + 3 < 4 * (M + 2) ^ 3 := by nlinarith [Nat.zero_le (M ^ 3), Nat.zero_le (M ^ 2)]
  have hlt : B ^ (2 * ((M + 4) * M) + 3) < B ^ (4 * (M + 2) ^ 3) := Nat.pow_lt_pow_right (by omega) hExpLt
  omega

end HasCommonZeroAt

end ConstructibleSolvability

open ConstructibleSolvability in
theorem certificate_from_nullstellensatz_holds : CertificateFromNullstellensatz := by
  intro hMain29 γ ι κ Ω _ _ _ _ _ M g Y c hM hY
  classical
  set N := bezoutDegreeBound M g
  have hA : ∀ β ia, Bounded2 g ((multiplicationCoeffMatrix N (N + g) fun i => splitVariables4 (Y i)) β ia) := by
    intro β ia
    simp only [multiplicationCoeffMatrix, Matrix.of_apply, coeff_monomial_mul', one_mul]
    split_ifs
    · exact bounded_split_variables_coeff (hY ia.1) _
    · exact (polynomial_bound_properties2 γ γ g g 0 0).2.1
  have he : ∀ β, Bounded2 g (oneCoeffVector (ι := ι) (MvPolynomial γ ℤ) (N + g) β) := by
    intro β
    simp only [oneCoeffVector, coeff_one]
    split_ifs
    · rw [← C_1]
      exact (polynomial_bound_properties2 γ γ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
    · exact (polynomial_bound_properties2 γ γ g g 0 0).2.1
  obtain ⟨μ, R, ⟨k, hk, hμB⟩, hRSpec, hR, hLast⟩ := exists_constructible_span_membership g _ _ hA he c
  have hcard : card (ι → Fin (N + g + 1)) + 1 ≤ (N + g + 1) ^ M + 1 := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hM) 1
  have hTotalDeg : ∀ i, (Y i).totalDegree ≤ g := fun i => (hY i).1
  refine ⟨μ, R, bounded_mono143 (mul_le_certificateBound_sub_one (hk.trans hcard)) hμB, hRSpec, fun r hr => ?_,
    fun Ω' _ _ _ c' h1 h2 => ?_⟩
  · obtain ⟨⟨k', hk', hB⟩, hrc⟩ := hR r hr
    exact ⟨bounded_mono143 ((mul_le_certificateBound_sub_one (hk'.trans hcard)).trans (Nat.sub_le _ _)) hB, hrc⟩
  · rw [hasCommonZero_iff_mem_span hMain29 hM Y hTotalDeg c', hasCommonZero_iff_mem_span hMain29 hM Y hTotalDeg c]
    exact not_congr (hLast Ω' c' h1 h2)

end ArithmeticCore.HeightGrowth
