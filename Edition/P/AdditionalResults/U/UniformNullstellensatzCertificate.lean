/- Reading edition
Reduces Nullstellensatz solvability to a linear system on coefficient matrices. Rank
conditions are certified by bounded integer minors, giving uniform certificates over all
algebraically closed characteristic zero fields.
-/

module
public import P.AdditionalResults.E.EffectiveNullstellensatzStatements
public import P.AdditionalResults.B.BoundedPolynomialClosureProperties

@[expose] public section

noncomputable section
namespace EffectiveAlgebra.Nullstellensatz2
open MvPolynomial EffectiveAlgebra.Vojta
open Fintype (card)

namespace UniformCertificate

section Linear
variable {K m n : Type} [Field K] [Fintype m] [Fintype n]

theorem exists_lin_indep_subfamily {V : Type} [AddCommGroup V] [Module K V] (v : n → V) {k : ℕ}
    (hk : k ≤ Module.finrank K (Submodule.span K (Set.range v))) :
    ∃ s : Fin k → n, LinearIndependent K (v ∘ s) := by
  obtain ⟨κ', a, ha, hSpanEq, hli⟩ := exists_linearIndependent' K v
  have : Finite κ' := Finite.of_injective a ha
  have : Fintype κ' := Fintype.ofFinite κ'
  rw [← hSpanEq, finrank_span_eq_card hli] at hk
  let e : Fin k ↪ κ' := (Fin.castLEEmb hk).trans (Fintype.equivFin κ').symm.toEmbedding
  exact ⟨a ∘ e, hli.comp e e.injective⟩

omit [Fintype m] in
theorem le_rank_of_minor_ne_zero (A : Matrix m n K) {k : ℕ} (r : Fin k → m) (s : Fin k → n)
    (h : (A.submatrix r s).det ≠ 0) : k ≤ A.rank := by
  have := A.rank_submatrix_le r s
  rwa [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at this

theorem exists_nonzero_minor (A : Matrix m n K) {k : ℕ} (hk : k ≤ A.rank) :
    ∃ (r : Fin k → m) (s : Fin k → n), (A.submatrix r s).det ≠ 0 := by
  rw [A.rank_eq_finrank_span_cols] at hk
  obtain ⟨s, hs⟩ := exists_lin_indep_subfamily A.col hk
  have hB : (A.submatrix id s).rank = k := by
    rw [← Matrix.rank_transpose]
    have : LinearIndependent K (Matrix.transpose (A.submatrix id s)).row := hs
    rw [this.rank_matrix, Fintype.card_fin]
  rw [Matrix.rank_eq_finrank_span_row] at hB
  obtain ⟨r, hr⟩ := exists_lin_indep_subfamily (A.submatrix id s).row hB.ge
  refine ⟨r, s, ?_⟩
  have : LinearIndependent K (A.submatrix r s).row := hr
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp this)).ne_zero

def augmentCol {R : Type} {p q : Type} (A : Matrix p q R) (e : p → R) : Matrix p (Option q) R :=
  Matrix.of fun i o => o.elim (e i) (A i)

omit [Fintype m] [Fintype n] in
theorem span_augment_cols (A : Matrix m n K) (e : m → K) :
    Submodule.span K (Set.range (augmentCol A e).col) = Submodule.span K (insert e (Set.range A.col)) := by
  congr 1
  ext v
  simp only [Set.mem_range, Set.mem_insert_iff, Option.exists]
  exact or_congr eq_comm Iff.rfl

theorem mem_span_iff_rank_le (A : Matrix m n K) (e : m → K) :
    e ∈ Submodule.span K (Set.range A.col) ↔ (augmentCol A e).rank ≤ A.rank := by
  rw [Matrix.rank_eq_finrank_span_cols A, Matrix.rank_eq_finrank_span_cols (augmentCol A e), span_augment_cols]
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

theorem bounded_mono16 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (polynomial_bound_properties_hold σ σ g g' P P).1 h hP

theorem minor_det_bounded {g : ℕ} {p q : Type} (A : Matrix p q (MvPolynomial γ ℤ)) (hA : ∀ i j, Bounded2 g (A i j))
    {k : ℕ} (r : Fin k → p) (s : Fin k → q) : Bounded2 (k * (g + k)) (A.submatrix r s).det := by
  have := (polynomial_bound_properties_hold γ (Fin k) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 (A.submatrix r s) fun i j => hA _ _
  simpa using this

theorem aeval_minor_det {L : Type} [Field L] (c : γ → L) {p q : Type} (A : Matrix p q (MvPolynomial γ ℤ))
    {k : ℕ} (r : Fin k → p) (s : Fin k → q) :
    aeval c (A.submatrix r s).det = ((A.map (aeval c)).submatrix r s).det := by
  rw [Matrix.submatrix_map]
  exact AlgHom.map_det (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] L) _

theorem augment_map {R S p q : Type} (f : R → S) (A : Matrix p q R) (e : p → R) :
    (augmentCol A e).map f = augmentCol (A.map f) fun i => f (e i) := by
  ext i o
  cases o <;> rfl

theorem span_membership_certificate {m n : Type} [Fintype m] [Fintype n] (g : ℕ) {Ω : Type} [Field Ω]
    (A : Matrix m n (MvPolynomial γ ℤ)) (e : m → MvPolynomial γ ℤ) (hA : ∀ i j, Bounded2 g (A i j))
    (he : ∀ i, Bounded2 g (e i)) (c : γ → Ω) :
    ∃ (μ : MvPolynomial γ ℤ) (R : Finset (MvPolynomial γ ℤ)), (∃ k ≤ card m + 1, Bounded2 (k * (g + k)) μ) ∧
      aeval c μ ≠ 0 ∧ (∀ r ∈ R, (∃ k ≤ card m + 1, Bounded2 (k * (g + k)) r) ∧ aeval c r = 0) ∧
      ∀ (L : Type) [Field L] (c' : γ → L), aeval c' μ ≠ 0 → (∀ r ∈ R, aeval c' r = 0) →
        ((fun i => aeval c' (e i)) ∈ Submodule.span L (Set.range (A.map (aeval c')).col) ↔
          (fun i => aeval c (e i)) ∈ Submodule.span Ω (Set.range (A.map (aeval c)).col)) := by
  classical
  have hDegreeBound : ∀ i o, Bounded2 g (augmentCol A e i o) := fun i o => by cases o <;> simp [augmentCol, he, hA]
  obtain ⟨j, hj⟩ : ∃ j, (A.map (aeval c)).rank = j := ⟨_, rfl⟩
  have hjm : j ≤ card m := hj ▸ Matrix.rank_le_card_height _
  by_cases hBounds2 : (fun i => aeval c (e i)) ∈ Submodule.span Ω (Set.range (A.map (aeval c)).col)
  · have hRankGe := (mem_span_iff_rank_le _ _).mp hBounds2
    rw [hj] at hRankGe
    obtain ⟨r, s, hrs⟩ := exists_nonzero_minor (A.map (aeval c)) hj.ge
    refine ⟨(A.submatrix r s).det, Finset.univ.image fun project2 : (Fin (j + 1) → m) × (Fin (j + 1) → Option n) =>
      ((augmentCol A e).submatrix project2.1 project2.2).det, ⟨j, by omega, minor_det_bounded A hA r s⟩,
      by rwa [aeval_minor_det], ?_, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, Prod.exists]
      rintro _ r' s' rfl
      refine ⟨⟨j + 1, by omega, minor_det_bounded _ hDegreeBound r' s'⟩, ?_⟩
      rw [aeval_minor_det, augment_map]
      by_contra h
      have := le_rank_of_minor_ne_zero _ r' s' h
      omega
    · intro L _ c' hμ hR
      simp only [hBounds2, iff_true]
      rw [mem_span_iff_rank_le]
      rw [aeval_minor_det] at hμ
      have h1 := le_rank_of_minor_ne_zero _ r s hμ
      have h2 : (augmentCol (A.map (aeval c')) fun i => aeval c' (e i)).rank < j + 1 := by
        by_contra h
        obtain ⟨r', s', h'⟩ := exists_nonzero_minor _ (not_lt.mp h)
        apply h'
        rw [← augment_map, ← aeval_minor_det]
        exact hR _ (Finset.mem_image.mpr ⟨(r', s'), Finset.mem_univ _, rfl⟩)
      omega
  · have hRankGe : j + 1 ≤ (augmentCol (A.map (aeval c)) fun i => aeval c (e i)).rank := by
      rw [mem_span_iff_rank_le, hj] at hBounds2
      omega
    obtain ⟨r, s, hrs⟩ := exists_nonzero_minor _ hRankGe
    refine ⟨((augmentCol A e).submatrix r s).det, Finset.univ.image fun project2 : (Fin (j + 1) → m) × (Fin (j + 1) → n) =>
      (A.submatrix project2.1 project2.2).det, ⟨j + 1, by omega, minor_det_bounded _ hDegreeBound r s⟩,
      by rwa [aeval_minor_det, augment_map], ?_, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, Prod.exists]
      rintro _ r' s' rfl
      refine ⟨⟨j + 1, by omega, minor_det_bounded _ hA r' s'⟩, ?_⟩
      rw [aeval_minor_det]
      by_contra h
      have := le_rank_of_minor_ne_zero _ r' s' h
      omega
    · intro L _ c' hμ hR
      simp only [hBounds2, iff_false]
      rw [mem_span_iff_rank_le]
      rw [aeval_minor_det, augment_map] at hμ
      have h1 := le_rank_of_minor_ne_zero _ r s hμ
      have h2 : (A.map (aeval c')).rank < j + 1 := by
        by_contra h
        obtain ⟨r', s', h'⟩ := exists_nonzero_minor _ (not_lt.mp h)
        apply h'
        rw [← aeval_minor_det]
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

theorem exists_fin_of_lt {b : ℕ} (s : ι →₀ ℕ) (hs : ∀ l, s l < b) : ∃ a : ι → Fin b, finToFinsupp a = s :=
  ⟨fun l => ⟨s l, hs l⟩, by ext l; simp⟩

def coeffMatrix3 {S : Type} [CommSemiring S] (N D : ℕ) (P : κ → MvPolynomial ι S) :
    Matrix (ι → Fin (D + 1)) (κ × (ι → Fin (N + 1))) S :=
  Matrix.of fun β ia => (monomial (finToFinsupp ia.2) 1 * P ia.1).coeff (finToFinsupp β)

def oneCoeffVector (S : Type) [CommSemiring S] (D : ℕ) : (ι → Fin (D + 1)) → S :=
  fun β => (1 : MvPolynomial ι S).coeff (finToFinsupp β)

theorem coeffMatrix_map {S T : Type} [CommSemiring S] [CommSemiring T] (f : S →+* T) (N D : ℕ)
    (P : κ → MvPolynomial ι S) : (coeffMatrix3 N D P).map f = coeffMatrix3 N D fun i => map f (P i) := by
  ext β ia
  rw [Matrix.map_apply, coeffMatrix3, coeffMatrix3, Matrix.of_apply, Matrix.of_apply, ← coeff_map, map_mul,
    map_monomial, map_one]

theorem oneCoeffVector_map {S T : Type} [CommSemiring S] [CommSemiring T] (f : S →+* T) (D : ℕ) (β : ι → Fin (D + 1)) :
    f (oneCoeffVector S D β) = oneCoeffVector T D β := by
  rw [oneCoeffVector, oneCoeffVector, ← coeff_map, map_one]

def cofactorPoly [DecidableEq ι] {K : Type} [CommSemiring K] {N : ℕ} (x : κ × (ι → Fin (N + 1)) → K) (i : κ) : MvPolynomial ι K :=
  ∑ α, monomial (finToFinsupp α) (x (i, α))

theorem coeffMatrix_mulVec [DecidableEq ι] [Fintype κ] {K : Type} [CommRing K] {N D : ℕ} (P : κ → MvPolynomial ι K)
    (x : κ × (ι → Fin (N + 1)) → K) (β : ι → Fin (D + 1)) :
    (coeffMatrix3 N D P).mulVec x β = (∑ i, cofactorPoly x i * P i).coeff (finToFinsupp β) := by
  simp only [Matrix.mulVec, dotProduct, coeffMatrix3, Matrix.of_apply, cofactorPoly, Fintype.sum_prod_type,
    Finset.sum_mul, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
  rw [coeff_monomial_mul', coeff_monomial_mul']
  split_ifs <;> ring

theorem coeff_mul_eq_zero_of_large {K : Type} [CommSemiring K] {N g : ℕ} {P : MvPolynomial ι K}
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

theorem combination_eq_one_of_mulVec [DecidableEq ι] [Fintype κ] {K : Type} [CommRing K] {N g : ℕ} (P : κ → MvPolynomial ι K)
    (hP : ∀ i, (P i).totalDegree ≤ g) (x : κ × (ι → Fin (N + 1)) → K)
    (hx : (coeffMatrix3 N (N + g) P).mulVec x = oneCoeffVector K (N + g)) : ∑ i, cofactorPoly x i * P i = 1 := by
  ext s
  by_cases hs : ∀ l, s l < N + g + 1
  · obtain ⟨β, rfl⟩ := exists_fin_of_lt s hs
    rw [← coeffMatrix_mulVec, hx]
    rfl
  · push Not at hs
    obtain ⟨l, hl⟩ := hs
    have hs0 : (0 : ι →₀ ℕ) ≠ s := by
      rintro rfl
      simp at hl
    rw [coeff_one, ite_eq_right hs0]
    simp only [cofactorPoly, Finset.sum_mul, coeff_sum]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun α _ => coeff_mul_eq_zero_of_large (N := N) (hP i) α _ (l := l) (by omega)

theorem cofactorPoly_of_coeffs [DecidableEq ι] {K : Type} [CommSemiring K] {N : ℕ} (H : κ → MvPolynomial ι K)
    (hH : ∀ i, (H i).totalDegree ≤ N) (i : κ) :
    cofactorPoly (N := N) (fun ia => (H ia.1).coeff (finToFinsupp ia.2)) i = H i := by
  ext s
  simp only [cofactorPoly, coeff_sum, coeff_monomial]
  by_cases hs : ∀ l, s l < N + 1
  · obtain ⟨α, rfl⟩ := exists_fin_of_lt s hs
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

def asPolynomialInUnknowns (Q : MvPolynomial (γ ⊕ ι) ℤ) : MvPolynomial ι (MvPolynomial γ ℤ) :=
  sumAlgEquiv ℤ ι γ (rename Sum.swap Q)

def specializeParams {L : Type} [CommRing L] (c : γ → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) : MvPolynomial ι L :=
  aeval (Sum.elim (fun v => C (c v)) X) Q

theorem map_embed_eq_specialize {L : Type} [CommRing L] (c : γ → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    map (aeval c).toRingHom (asPolynomialInUnknowns Q) = specializeParams c Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [asPolynomialInUnknowns, specializeParams]
  | add p q hp hq => simp only [asPolynomialInUnknowns, specializeParams, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [asPolynomialInUnknowns, specializeParams, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

theorem eval_specialize {L : Type} [CommRing L] (c : γ → L) (y : ι → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    eval y (specializeParams c Q) = aeval (Sum.elim c y) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [specializeParams]
  | add p q hp hq => simp only [specializeParams, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [specializeParams, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

theorem specialize_degree_le {L : Type} [CommRing L] (c : γ → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    (specializeParams c Q).totalDegree ≤ Q.totalDegree := by
  conv_lhs => rw [specializeParams, Q.as_sum, map_sum]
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
theorem embed_coeff_bounded {g : ℕ} {Q : MvPolynomial (γ ⊕ ι) ℤ} (hQ : Bounded2 g Q) (a : ι →₀ ℕ) :
    Bounded2 g ((asPolynomialInUnknowns Q).coeff a) :=
  (polynomial_bound_properties_hold ι γ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _
    ((polynomial_bound_properties_hold (γ ⊕ ι) (ι ⊕ γ) g g Q 0).2.2.2.2.2.2.2.2.2.1 hQ Sum.swap) a

theorem degree_budget_mono {M M' : ℕ} (h : M ≤ M') (g : ℕ) : certificateDegreeBound2 M g ≤ certificateDegreeBound2 M' g :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

theorem solvable_iff_linear_system (hMain29 : EffectiveWeakNullstellensatz) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {M g : ℕ}
    (hM : card ι ≤ M) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (hY : ∀ i, (Y i).totalDegree ≤ g) (c : γ → Ω) :
    HasCommonZeroAt Y c ↔ (fun β => aeval c (oneCoeffVector (ι := ι) (MvPolynomial γ ℤ) (certificateDegreeBound2 M g + g) β)) ∉
      Submodule.span Ω (Set.range ((coeffMatrix3 (certificateDegreeBound2 M g) (certificateDegreeBound2 M g + g)
        fun i => asPolynomialInUnknowns (Y i)).map (aeval c)).col) := by
  set N := certificateDegreeBound2 M g
  set P : κ → MvPolynomial ι Ω := fun i => specializeParams c (Y i) with hPEq
  have hP : ∀ i, (P i).totalDegree ≤ g := fun i => (specialize_degree_le c (Y i)).trans (hY i)
  have hMapEq : (coeffMatrix3 N (N + g) fun i => asPolynomialInUnknowns (Y i)).map (aeval c) = coeffMatrix3 N (N + g) P := by
    rw [show (⇑(aeval c) : MvPolynomial γ ℤ → Ω) = ⇑(aeval c).toRingHom from rfl, coeffMatrix_map]
    simp only [map_embed_eq_specialize, hPEq]
  have hEvalEq : (fun β => aeval c (oneCoeffVector (ι := ι) (MvPolynomial γ ℤ) (N + g) β)) = oneCoeffVector Ω (N + g) :=
    funext fun β => oneCoeffVector_map (aeval c).toRingHom _ β
  rw [hMapEq, hEvalEq, ← Matrix.range_mulVecLin, LinearMap.mem_range]
  simp only [Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨y, hy⟩ ⟨x, hx⟩
    have h1 := congrArg (eval y) (combination_eq_one_of_mulVec P hP x hx)
    simp [hPEq, eval_specialize, hy] at h1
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
        eval_specialize] at h
      exact h)
    refine ⟨fun ia => (H ia.1).coeff (finToFinsupp ia.2), funext fun β => ?_⟩
    rw [coeffMatrix_mulVec]
    have hc : ∀ i, cofactorPoly (N := N) (fun ia => (H ia.1).coeff (finToFinsupp ia.2)) i = H i :=
      cofactorPoly_of_coeffs H fun i => (hH i).trans (degree_budget_mono hM g)
    simp only [hc, hsum]
    rfl

theorem minor_size_le_budget {M g k : ℕ} (hk : k ≤ (certificateDegreeBound2 M g + g + 1) ^ M + 1) :
    k * (g + k) ≤ uniformCertificateBound M g - 1 := by
  unfold uniformCertificateBound
  obtain ⟨B, hB⟩ : ∃ B, B = g + M + 3 := ⟨_, rfl⟩
  rw [← hB]
  have hOneLePow : ∀ e, 1 ≤ B ^ e := fun e => Nat.one_le_pow _ _ (by omega)
  have h1 : certificateDegreeBound2 M g + g + 1 ≤ B ^ (M + 4) := by
    have ha : certificateDegreeBound2 M g ≤ B ^ (M + 3) := by
      rw [certificateDegreeBound2, pow_succ' B (M + 2)]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    have hb : g + 1 ≤ B ^ (M + 3) := (show g + 1 ≤ B by omega).trans (Nat.le_self_pow (by omega) _)
    calc certificateDegreeBound2 M g + g + 1 ≤ 2 * B ^ (M + 3) := by omega
      _ ≤ B * B ^ (M + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = B ^ (M + 4) := (pow_succ' B (M + 3)).symm
  have hS : (certificateDegreeBound2 M g + g + 1) ^ M ≤ B ^ ((M + 4) * M) := by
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

end UniformCertificate

open UniformCertificate in
theorem uniform_nullstellensatz_certificate : UniformCertificateOfNullstellensatz := by
  intro hMain29 γ ι κ Ω _ _ _ _ _ M g Y c hM hY
  classical
  set N := certificateDegreeBound2 M g
  have hA : ∀ β ia, Bounded2 g ((coeffMatrix3 N (N + g) fun i => asPolynomialInUnknowns (Y i)) β ia) := by
    intro β ia
    simp only [coeffMatrix3, Matrix.of_apply, coeff_monomial_mul', one_mul]
    split_ifs
    · exact embed_coeff_bounded (hY ia.1) _
    · exact (polynomial_bound_properties_hold γ γ g g 0 0).2.1
  have he : ∀ β, Bounded2 g (oneCoeffVector (ι := ι) (MvPolynomial γ ℤ) (N + g) β) := by
    intro β
    simp only [oneCoeffVector, coeff_one]
    split_ifs
    · rw [← C_1]
      exact (polynomial_bound_properties_hold γ γ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
    · exact (polynomial_bound_properties_hold γ γ g g 0 0).2.1
  obtain ⟨μ, R, ⟨k, hk, hμB⟩, hRSpec, hR, hLast⟩ := span_membership_certificate g _ _ hA he c
  have hcard : card (ι → Fin (N + g + 1)) + 1 ≤ (N + g + 1) ^ M + 1 := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hM) 1
  have hTotalDeg : ∀ i, (Y i).totalDegree ≤ g := fun i => (hY i).1
  refine ⟨μ, R, bounded_mono16 (minor_size_le_budget (hk.trans hcard)) hμB, hRSpec, fun r hr => ?_,
    fun Ω' _ _ _ c' h1 h2 => ?_⟩
  · obtain ⟨⟨k', hk', hB⟩, hrc⟩ := hR r hr
    exact ⟨bounded_mono16 ((minor_size_le_budget (hk'.trans hcard)).trans (Nat.sub_le _ _)) hB, hrc⟩
  · rw [solvable_iff_linear_system hMain29 hM Y hTotalDeg c', solvable_iff_linear_system hMain29 hM Y hTotalDeg c]
    exact not_congr (hLast Ω' c' h1 h2)

end EffectiveAlgebra.Nullstellensatz2
