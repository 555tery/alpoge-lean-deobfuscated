/- Reading edition
Bounds Ackermann iterates and polynomial supports, then relates comparison of bounded
polynomial evaluations to comparison on finite stages of field closure.
-/

import P.SpecialPoints.L.LeveledFieldOperationClosure

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.FieldClosureComparison
open Set
theorem ack_succ_add_eq_iterate (m j R : ℕ) : (ack m)^[j] R ≤ ack (m + 1) (R + j) := by
  induction j with
  | zero => exact (lt_ack_right _ _).le
  | succ j t => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right m t
theorem hStep16 (y : ℕ) : 2 ^ y ≤ ack 3 y := by have := Nat.two_pow_pos y; rw [ack_three, pow_add]; omega
section
variable {x y : ℕ} (h : x ≤ y)
include h
theorem leading_block_matrix_bound : 2 * x + 3 ≤ ack 4 y := ack_two x ▸ ack_le_ack (by omega) h
theorem two_pow_le_ack_four : 2 ^ x ≤ ack 4 y := (hStep16 x).trans (ack_le_ack (by omega) h)
theorem ack_three_le_iterated_bound {z : ℕ} (h' : z ≤ y) : x * z ≤ ack 4 (ack 4 y) :=
  (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le).trans (pow_add 2 x z ▸ two_pow_le_ack_four (by have := leading_block_matrix_bound (le_refl y); omega))
theorem hMulLeftLe (j : ℕ) : x ≤ (ack 4)^[j] y := h.trans (Function.id_le_iterate_of_id_le (fun _ => (lt_ack_right _ _).le) j y)
end
theorem hGrowth10 {R c : ℕ} (h : 9 ≤ R) (l : c ≤ 99 * R) : (ack 4)^[c] R ≤ ack 6 R := by
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 8 + 1 := ⟨R - 9, by omega⟩
  have := (pow_add 2 r 8).ge.trans (two_pow_le_ack_four (le_refl (r + 8)))
  have := @Nat.lt_two_pow_self r
  have := leading_block_matrix_bound (leading_block_matrix_bound (le_refl (ack 4 (r + 8))))
  have := (ack_succ_add_eq_iterate 4 3 (r + 8)).trans ((ack_mono_right 5 (show r + 8 + 3 ≤ ack 6 (r + 7) from
    (show _ ≤ 2 * (r + 7) + 3 by omega).trans ((leading_block_matrix_bound le_rfl).trans (ack_le_ack (by omega) le_rfl)))).trans_eq (ack_succ_succ 5 _).symm)
  exact (ack_succ_add_eq_iterate 4 c _).trans ((ack_mono_right 5 (le_trans (show _ ≤ ack 4 (ack 4 (ack 4 (r + 8))) by omega) this)).trans_eq
    (ack_succ_succ 5 _).symm)
section
variable {K K' : Type} [Field K] [Field K'] {r : K → K → Prop} {r' : K' → K' → Prop} (ρ : UniformPowerComparison r) (ρ' : UniformPowerComparison r') {S : Set (K × K')}
include ρ ρ'
theorem exists_power_series_correction (c : Core r r') (f : S.Finite) {k : ℕ} (h : withinBounds r r' (valClosure ((ack 4)^[7] k) S)) (b : K) :
    ∃ b', withinBounds r r' (valClosure k (insert (b, b') S)) := by
  have p : 8 ^ (2 * k + 2) ≤ (ack 4)^[4] k := by
    have := leading_block_matrix_bound (leading_block_matrix_bound (leading_block_matrix_bound (le_refl k)))
    rw [show 8 = 2 ^ 3 from rfl, ← pow_mul]; exact two_pow_le_ack_four (le_trans (by omega) this)
  have q := leading_block_matrix_bound (ack_mono_right 4 (ack_mono_right 4 p))
  have q' : _ ≤ ack 4 (ack 4 _) := hMulLeftLe (le_refl (8 ^ (2 * k + 2))) 2
  have q'' := ack_mono_right 4 (ack_mono_right 4 (Nat.pow_le_pow_left (show 2 ≤ 8 by omega) (2 * k + 2)))
  exact (c _ _ (closure_finite_of_finite f) (h.mono fun _ a => up (val_closure_subset_add subset_rfl a) (le_trans (by omega) q)) b).imp fun _ h =>
    (h.mono (image_mono fun _ a => Poly2.mono a (fun _ => base_proof) le_rfl)).generatorInAdjoin ρ ρ'
theorem exists_extension_within_bounds (c : Core r r') (f : S.Finite) {ι : Type} (b : ι → K) (s : Finset ι) : ∀ k, withinBounds r r' (valClosure ((ack 4)^[7 * s.card] k) S) →
    ∃ b' : ι → K', withinBounds r r' (valClosure k (S ∪ (fun i => (b i, b' i)) '' s)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun k h => ⟨0, by simpa using h⟩
  | insert i s n t =>
    intro k h
    rw [Finset.card_insert_of_notMem n, mul_add, Function.iterate_add_apply] at h
    obtain ⟨b', h⟩ := t _ h
    obtain ⟨x, h⟩ := exists_power_series_correction ρ ρ' c (f.union (s.finite_toSet.image _)) h (b i)
    refine ⟨Function.update b' i x, h.mono (mono26 ?_)⟩
    rintro _ (a | ⟨j, a, rfl⟩)
    · exact .inr (.inl a)
    obtain rfl | a := Finset.mem_insert.1 a
    exacts [.inl (by simp), .inr (.inr ⟨j, a, by simp [Function.update_of_ne (ne_of_mem_of_not_mem a n)]⟩)]
end
theorem StepClosedFiltration.sum2 {A ι : Type} [CommRing A] {G : ℕ → Set A} (g : StepClosedFiltration G) {k : ℕ} {s : Finset ι} {x : ι → A} (h : ∀ i ∈ s, x i ∈ G k) :
    ∑ i ∈ s, x i ∈ G (k + s.card) := by
  induction s using Finset.cons_induction with
  | empty => exact g.up (Nat.zero_le _) g.one.1
  | cons i s n t =>
    rw [Finset.sum_cons, Finset.card_cons]
    exact ((g.st _ _ (g.up (Nat.le_add_right _ _) (h i (by simp)))).2.2 _ (t fun i m => h i (by simp [m]))).1
open MvPolynomial
variable {σ K : Type} [Fintype σ] [Field K] {P : MvPolynomial σ K} {d : ℕ}
theorem exponent_le_of_total_degree_le4 (h : P.totalDegree ≤ d) {m} (a : m ∈ P.support) (i : σ) : m i ≤ d :=
  (monomial_le_degreeOf i a).trans ((degreeOf_le_totalDegree P i).trans h)
theorem support_card_le_degree_succ_pow (h : P.totalDegree ≤ d) : P.support.card ≤ (d + 1) ^ Fintype.card σ := by
  classical
  simpa using Finset.card_le_card_of_injOn (s := P.support) (t := Fintype.piFinset fun _ : σ => Finset.range (d + 1)) (fun m => ⇑m)
    (fun m a => by simpa [Nat.lt_succ_iff] using exponent_le_of_total_degree_le4 h a) DFunLike.coe_injective.injOn
theorem StepClosedFiltration.modularAction {N : ℕ → Set K} (g : StepClosedFiltration N) :
    StepClosedFiltration fun j => {P : MvPolynomial σ K | P.totalDegree ≤ 2 ^ j ∧ ∀ m, P.coeff m ∈ N (2 ^ ((j + 1) * (Fintype.card σ + 2)))} := by
  classical
  have z : ∀ {k}, 0 ∈ N k := g.up (Nat.zero_le _) g.one.1
  refine ⟨⟨⟨by simp, fun _ => z⟩, by simp, fun m => by rw [coeff_one]; split_ifs; exacts [g.up (Nat.zero_le _) g.one.2, z]⟩, fun j P p => ?_⟩
  have c : 2 ^ ((j + 1) * (Fintype.card σ + 2)) + 1 + P.support.card ≤ 2 ^ ((j + 1 + 1) * (Fintype.card σ + 2)) := by
    have := (support_card_le_degree_succ_pow p.1).trans ((Nat.pow_le_pow_left (Nat.pow_lt_pow_succ one_lt_two) _).trans ((pow_mul 2 _ _).ge.trans
      (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.le_add_right _ 2)))))
    have := (pow_add 2 _ 2).ge.trans (Nat.pow_le_pow_right two_pos
      (show (j + 1) * (Fintype.card σ + 2) + 2 ≤ (j + 1 + 1) * (Fintype.card σ + 2) by nlinarith))
    have := Nat.two_pow_pos ((j + 1) * (Fintype.card σ + 2))
    omega
  have e : 2 ^ j ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right two_pos j.le_succ
  refine ⟨⟨p.1.trans e, fun m => g.up (by omega) (p.2 m)⟩, ⟨(totalDegree_neg P).trans_le (p.1.trans e), fun m =>
    g.up (by omega) (g.st _ _ (p.2 m)).2.1⟩, fun Q q => ⟨⟨(totalDegree_add P Q).trans ((max_le p.1 q.1).trans e), fun m =>
      g.up (by omega) ((g.st _ _ (p.2 m)).2.2 _ (q.2 m)).1⟩, (totalDegree_mul P Q).trans (by have := p.1; have := q.1; omega), fun m => ?_⟩⟩
  rw [P.as_sum, Finset.sum_mul, coeff_sum]
  exact g.up c (g.sum2 fun i _ => by rw [coeff_monomial_mul']; split_ifs; exacts [((g.st _ _ (p.2 _)).2.2 _ (q.2 _)).2, z])
variable (N : Set K) (a a' : σ → K)
def diagonalUnionCoordPairs : Set (K × K) := (fun z => (z, z)) '' N ∪ range fun i => (a i, a' i)
variable {N}
theorem eval_mvPolynomial_mem (h : P.totalDegree ≤ d) (c : ∀ m, P.coeff m ∈ N) :
    (eval a P, eval a' P) ∈ valClosure (d + Fintype.card σ + 1 + (d + 1) ^ Fintype.card σ) (diagonalUnionCoordPairs N a a') := by
  rw [show (eval a P, eval a' P) = ∑ m ∈ P.support, (P.coeff m, P.coeff m) * ∏ i, (a i, a' i) ^ m i from
    Prod.ext (by simp [eval_eq', Prod.fst_sum, Prod.fst_prod]) (by simp [eval_eq', Prod.snd_sum, Prod.snd_prod])]
  exact up (sum2 fun m b => mul (base_proof (.inl ⟨_, c m, rfl⟩)) (abelianProd (k := d) fun i _ => up (pow (k := 0) (base_proof (.inr ⟨i, rfl⟩)) _)
    (by have := exponent_le_of_total_degree_le4 h b i; omega))) (Nat.add_le_add_left (support_card_le_degree_succ_pow h) _)
theorem closure_comparison_of_poly_eval {r r' : K → K → Prop} (ρ : UniformPowerComparison r) (ρ' : UniformPowerComparison r') {N : ℕ → Set K} (g : StepClosedFiltration N) {k : ℕ}
    (h : withinBounds r r' ((fun P => (eval a P, eval a' P)) '' {P : MvPolynomial σ K | P.totalDegree ≤ 2 ^ (2 * k + 2) ∧
      ∀ m, P.coeff m ∈ N (2 ^ ((2 * k + 2 + 1) * (Fintype.card σ + 2)))})) : withinBounds r r' (valClosure k (diagonalUnionCoordPairs (N 0) a a')) := by
  classical
  have t := g.modularAction (σ := σ)
  have u : N 0 ⊆ N (2 ^ ((0 + 1) * (Fintype.card σ + 2))) := g.up (Nat.zero_le _)
  refine withinBounds.rescaleUnit ρ ρ' (G := fun j => (eval a).prod (eval a') '' {P : MvPolynomial σ K | P.totalDegree ≤ 2 ^ j ∧
    ∀ m, P.coeff m ∈ N (2 ^ ((j + 1) * (Fintype.card σ + 2)))}) ⟨⟨⟨_, t.one.1, map_zero _⟩, _, t.one.2, map_one _⟩, ?_⟩ ?_ h
  · rintro j _ ⟨P, p, rfl⟩
    obtain ⟨b, c, e⟩ := t.st j P p
    exact ⟨⟨_, b, rfl⟩, ⟨_, c, map_neg _ _⟩, by rintro _ ⟨Q, q, rfl⟩; exact ⟨⟨_, (e Q q).1, map_add _ _ _⟩, _, (e Q q).2, map_mul _ _ _⟩⟩
  · rintro _ (⟨z, m, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨C z, ⟨by simp, fun i => by rw [coeff_C]; split_ifs; exacts [u m, u g.one.1]⟩, by simp [RingHom.prod_apply]⟩
    · exact ⟨X i, ⟨by simp, fun j => by rw [X, coeff_monomial]; split_ifs; exacts [u g.one.2, u g.one.1]⟩, by simp [RingHom.prod_apply]⟩
end PureShimuraBounds2.FieldClosureComparison
