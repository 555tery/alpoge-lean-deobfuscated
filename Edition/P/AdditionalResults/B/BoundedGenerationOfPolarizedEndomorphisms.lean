/- Reading edition
Combines bounded trace generation with a construction of the adjoint involution and
transfers polarization finiteness bounds to Hermitian forms over the endomorphism ring.
-/

import P.AdditionalResults.H.HermitianFinitenessAndCongruenceLifting
import P.Periods.P.PolarizationBoundsAndLevelExtension
import P.Periods.E.ExplicitArithmeticAndThetaBoundFunctions

namespace EndomorphismBounds

open Matrix Module

variable {R : Type} [Ring R] [StarRing R] {τ : R →+ ℤ} {N : ℕ}

def boundedTraceSpan (τ : R →+ ℤ) (s : ℕ) : Submodule ℤ R := Submodule.span ℤ {y | τ (star y * y) ≤ s}

private theorem bounded_trace_span_mono : Monotone (boundedTraceSpan τ) :=
  fun _ _ h => Submodule.span_mono fun _ hy => le_trans (α := ℤ) hy (Nat.cast_le.2 h)

theorem IsPositiveSubmultiplicativeTrace.mul_mem_boundedTraceSpan_sq (hτ : IsPositiveSubmultiplicativeTrace τ) {s : ℕ} {x y : R} (hx : x ∈ boundedTraceSpan τ s)
    (hy : y ∈ boundedTraceSpan τ s) :
    x * y ∈ boundedTraceSpan τ (s ^ 2) := by
  have := Submodule.mul_mem_mul hx hy
  rw [boundedTraceSpan, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have h0 : 0 ≤ τ (star b * b) := by
    rcases eq_or_ne b 0 with rfl | h0
    · simp
    · exact (hτ.pos b h0).le
  exact (hτ.mul_le a b).trans ((mul_le_mul ha hb h0 (Nat.cast_nonneg s)).trans_eq (by
    push_cast; ring))

theorem IsPositiveSubmultiplicativeTrace.star_mem_bounded_trace_span (hτ : IsPositiveSubmultiplicativeTrace τ) {s : ℕ} {x : R} (hx : x ∈ boundedTraceSpan τ s) :
    star x ∈ boundedTraceSpan τ s := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (by rwa [Set.mem_ofPred_eq, star_star, hτ.comm])
  | zero => simp
  | add y z _ _ hy hz => simpa using add_mem hy hz
  | smul a y _ hy => simpa only [star_zsmul] using Submodule.smul_mem _ a hy

def IsPositiveSubmultiplicativeTrace.boundedSpanSubalgebra (hτ : IsPositiveSubmultiplicativeTrace τ) {s n : ℕ} (h1 : τ 1 ≤ s) (hn : n ≠ 0)
    (h : ∀ x ∈ boundedTraceSpan τ (s ^ 2), n • x ∈ boundedTraceSpan τ s) : StarSubalgebra ℤ R where
  carrier := {x | ∃ m : ℕ, m ≠ 0 ∧ m • x ∈ boundedTraceSpan τ s}
  mul_mem' := fun ⟨a, ha, hx⟩ ⟨b, hb, hy⟩ => ⟨n * (a * b), by positivity, by
    simpa only [smul_mul_smul_comm, smul_smul] using h _ (hτ.mul_mem_boundedTraceSpan_sq hx hy)⟩
  add_mem' := fun ⟨a, ha, hx⟩ ⟨b, hb, hy⟩ => ⟨a * b, by positivity, by
    simpa only [smul_add, smul_smul, mul_comm b] using add_mem (nsmul_mem hx b) (nsmul_mem hy a)⟩
  algebraMap_mem' r := ⟨1, one_ne_zero, by
    rw [one_smul, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span (by simpa using h1))⟩
  star_mem' := fun ⟨a, ha, hx⟩ => ⟨a, ha, by simpa only [star_nsmul] using hτ.star_mem_bounded_trace_span hx⟩

section
variable {M : Type} [AddCommGroup M] [Module.Finite ℤ M]

theorem exists_smul_le_of_monotone [Module.Free ℤ M] {A : ℕ → Submodule ℤ M} (hA : Monotone A) :
    ∃ k ≤ finrank ℤ M, ∃ n : ℕ, n ≠ 0 ∧ ∀ x ∈ A (k + 1), n • x ∈ A k := by
  obtain ⟨k, hk, hr⟩ : ∃ k ≤ finrank ℤ M, finrank ℤ (A k) = finrank ℤ (A (k + 1)) := by
    by_contra! hc
    have : ∀ k ≤ finrank ℤ M + 1, k ≤ finrank ℤ (A k) := fun k hk => by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        exact (ih (by omega)).trans_lt ((Submodule.finrank_mono (hA k.le_succ)).lt_of_ne (hc k (by
          omega)))
    exact absurd ((this _ le_rfl).trans (Submodule.finrank_le _)) (Nat.not_succ_le_self _)
  have : Finite (A (k + 1) ⧸ (A k).comap (A (k + 1)).subtype) :=
    Submodule.finiteQuotientOfFreeOfRankEq _
    ((Submodule.comapSubtypeEquivOfLe (hA k.le_succ)).finrank_eq.trans hr)
  exact ⟨k, hk, Nat.card (A (k + 1) ⧸ (A k).comap (A (k + 1)).subtype), Nat.card_pos.ne',
    fun x hx =>
    AddSubgroup.nsmul_index_mem ((A k).comap (A (k + 1)).subtype).toAddSubgroup ⟨x, hx⟩⟩

theorem mem_of_saturated_and_divisible {S : Submodule ℤ M} (hS : ∀ n : ℕ, n ≠ 0 → ∀ x, n • x ∈ S →
    x ∈ S)
    (h : ∀ x, ∃ d : ℕ, 1 < d ∧ ∃ y, x - d • y ∈ S) (x : M) : x ∈ S := by
  by_contra hx
  obtain ⟨_, ⟨a, ha, rfl⟩, hm⟩ :=
    set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian ℤ M)
    ((fun a => S ⊔ ℤ ∙ a) '' {a | a ∉ S}) ⟨_, x, hx, rfl⟩
  obtain ⟨d, hd, y, hy⟩ := h a
  have h1 : S ⊔ ℤ ∙ a ≤ S ⊔ ℤ ∙ y :=
    sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).2 (by
    rw [← sub_add_cancel a (d • y)]
    exact Submodule.add_mem_sup hy (nsmul_mem (Submodule.mem_span_singleton_self y) d)))
  have h2 : y ∈ S ⊔ ℤ ∙ a := by
    rw [h1.eq_of_not_lt (hm _ ⟨y, fun h0 => ha (by simpa using add_mem hy (nsmul_mem h0 d)), rfl⟩)]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)
  obtain ⟨z, hz, _, ⟨k, rfl⟩, rfl⟩ : ∃ z ∈ S, ∃ w, (∃ k : ℤ, k • a = w) ∧ z + w = y := by
    simpa only [Submodule.mem_span_singleton] using Submodule.mem_sup.1 h2
  have h3 : (1 - d * k) • a ∈ S := by
    convert add_mem hy (nsmul_mem hz d) using 1
    module
  refine ha (hS (1 - d * k).natAbs (fun h0 => ?_) a ?_)
  · have := Int.eq_one_of_mul_eq_one_right (Nat.cast_nonneg d)
      (sub_eq_zero.1 (Int.natAbs_eq_zero.1 h0)).symm
    omega
  · rw [← natCast_zsmul, ← Int.sign_mul_self_eq_natAbs, mul_smul]
    exact Submodule.smul_mem _ _ h3

end

theorem HasEquivalentPair.exists_nsmul_mem_closure_of_small_trace [Module.Free ℤ R] [Module.Finite ℤ R] (hτ : IsPositiveSubmultiplicativeTrace τ)
    (h1 : τ 1 ≤ N)
    (hr : finrank ℤ R ≤ N ^ 2) (h : HasEquivalentPair R (Fin 4) N) (x : R) :
    ∃ n : ℕ, n ≠ 0 ∧ n • x ∈ AddSubgroup.closure {y | τ (star y * y) ≤ traceGenerationBound N} := by
  have : IsAddTorsionFree R := .of_isTorsionFree ℤ R
  set t := Nat.fermatNumber (N + 1) ^ 2 * (N + 1) with ht
  have hF : ∀ k, 1 < Nat.fermatNumber k := fun k => one_lt_two.trans (Nat.two_lt_fermatNumber k)
  have h0 : N + 1 ≤ t := Nat.le_mul_of_pos_left _ (pow_pos (zero_lt_one.trans (hF _)) 2)
  have mono : Monotone fun k => t ^ 2 ^ k := fun _ _ hk =>
    Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right two_pos hk)
  obtain ⟨k, hk, n, hn, hs⟩ := exists_smul_le_of_monotone ((bounded_trace_span_mono (τ := τ)).comp mono)
  have hStrictAtK : t ≤ t ^ 2 ^ k := Nat.le_self_pow (by positivity) t
  let S := hτ.boundedSpanSubalgebra (s := t ^ 2 ^ k) (h1.trans (Nat.cast_le.2 (by omega))) hn (by
    rw [← pow_mul, ← pow_succ]
    exact hs)
  have sat : ∀ d : ℕ, d ≠ 0 → ∀ x, d • x ∈ S → x ∈ S := fun d hd x ⟨m, hm, hx⟩ =>
    ⟨m * d, mul_ne_zero hm hd, by rwa [mul_smul]⟩
  obtain ⟨m, hm, hx⟩ : x ∈ S :=
    mem_of_saturated_and_divisible (S := Subalgebra.toSubmodule S.toSubalgebra) sat
    (fun α => by
      obtain ⟨a, a', ha, u, hu⟩ := (h.of_equiv4 (finSumFinEquiv (m := 2) (n := 2))).exists_graph_congruence_similitude
        (d := fun k => Nat.fermatNumber (k + 1)) (b := fun k => 2 ^ (2 ^ (k : ℕ) - 1)) (fun k => by
          have := Nat.two_pow_pos k
          rw [Nat.fermatNumber, ← pow_mul, show 4 = 2 ^ 2 from rfl, ← pow_add]
          congr 2
          omega) (σ := !![0, α; -star α, 0]) (by ext i j; fin_cases i <;> fin_cases j <;> simp)
      refine ⟨_, hF (a + 1), hu.exists_entry_sub_smul_mem hτ S (sat _ (ne_zero_of_lt (hF _)))
        (ne_zero_of_lt (hF _))
        (ne_zero_of_lt (hF _)) (Nat.coprime_fermatNumber_fermatNumber fun h => ha (Fin.ext (by
          omega)))
        (fun i k => ⟨1, one_ne_zero, ?_⟩) 0 1⟩
      rw [one_smul]
      refine Submodule.subset_span ((hu.trace_star_mul_entry_le hτ i k).trans
        ((mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans ?_))
      rw [← Nat.cast_mul, Nat.cast_le]
      refine le_trans ?_ hStrictAtK
      rw [ht, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.fermatNumber_mono a.2) (Nat.fermatNumber_mono a'.2))
        N.le_succ) x
  refine ⟨m, hm, ?_⟩
  rw [← Submodule.span_int_eq_addSubgroupClosure]
  exact bounded_trace_span_mono (mono (hk.trans hr)) hx

end EndomorphismBounds

namespace Reduction24

open Matrix EndomorphismBounds

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {N : ℕ}

section
variable {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S]

private def flattenBlockMatrix (M : Matrix ι ι (Matrix κ κ S)) : Matrix (κ × ι) (κ × ι) S :=
  of fun p q => M p.2 q.2 p.1 q.1

omit [DecidableEq κ] [DecidableEq ι] in
private theorem flatten_mul2 (M M' : Matrix ι ι (Matrix κ κ S)) :
    flattenBlockMatrix (M * M') = flattenBlockMatrix M * flattenBlockMatrix M' := by
  ext p q
  simp [flattenBlockMatrix, mul_apply, Fintype.sum_prod_type_right, Matrix.sum_apply]

omit [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [CommRing S] in
private theorem flatten_bijective : Function.Bijective (flattenBlockMatrix : Matrix ι ι (Matrix κ κ S) → _) :=
  ⟨fun _ _ e => by ext i k a b; exact congrFun₂ e (a, i) (b, k),
    fun T => ⟨of fun i k => of fun a b => T (a, i) (b, k), rfl⟩⟩

omit [Fintype κ] [DecidableEq κ] [Fintype ι] in
private theorem flatten_diagonal_eq_block_diagonal (A : Matrix κ κ S) :
    flattenBlockMatrix (diagonal fun _ : ι => A) = blockDiagonal fun _ => A := by
  ext p q
  simp only [flattenBlockMatrix, of_apply, diagonal_apply, blockDiagonal_apply]
  split_ifs <;> rfl

private theorem mem_endomorphisms_iff_commute {T : Matrix κ κ ℤ} :
    T ∈ endomorphismRing j ↔ j * T.map ((↑) : ℤ → ℝ) = T.map ((↑) : ℤ → ℝ) * j := by
  simp only [endomorphismRing, Subring.mem_comap, Subring.mem_centralizer_iff, Set.mem_singleton_iff,
    forall_eq]
  rfl

private theorem flatten_mem_endomorphisms_iff {M : Matrix ι ι (Matrix κ κ ℤ)} :
    flattenBlockMatrix M ∈ endomorphismRing (blockDiagonal fun _ : ι => j) ↔ ∀ i k, M i k ∈ endomorphismRing j := by
  have e : (flattenBlockMatrix M).map ((↑) : ℤ → ℝ) = flattenBlockMatrix (M.map fun A => A.map (↑)) := rfl
  rw [mem_endomorphisms_iff_commute, e, ← flatten_diagonal_eq_block_diagonal, ← flatten_mul2, ← flatten_mul2, flatten_bijective.1.eq_iff,
    ← ext_iff]
  simp only [diagonal_mul, mul_diagonal, map_apply, mem_endomorphisms_iff_commute]

omit [DecidableEq κ] in
private theorem pos_def_block_diagonal {P : Matrix κ κ ℝ} (h : P.PosDef) :
    (blockDiagonal fun _ : ι => P).PosDef := by
  refine .of_dotProduct_mulVec_pos (isHermitian_blockDiagonal_iff.2 fun _ => h.1) fun x hx => ?_
  have e : star x ⬝ᵥ (blockDiagonal fun _ : ι => P) *ᵥ x =
      ∑ i, star (fun a => x (a, i)) ⬝ᵥ P *ᵥ fun a => x (a, i) := by
    simp [dotProduct, mulVec, Fintype.sum_prod_type_right, blockDiagonal_apply]
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hx
  rw [e]
  exact Finset.sum_pos' (fun _ _ => h.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨p.2, Finset.mem_univ _, h.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨p.1, hp⟩)⟩

private theorem IsPrincipalPolarization.blockDiagonal4 (h : IsPrincipalPolarization j E) :
    IsPrincipalPolarization (blockDiagonal fun _ : ι => j) (blockDiagonal fun _ : ι => E) where
  square := by
    rw [← blockDiagonal_mul, ← blockDiagonal_one, ← blockDiagonal_neg]
    simp only [h.square]
    rfl
  alternating := by
    rw [blockDiagonal_transpose, ← blockDiagonal_neg]
    simp only [h.alternating]
    rfl
  positive := by
    rw [blockDiagonal_transpose, blockDiagonal_map _ _ Int.cast_zero, ← blockDiagonal_mul]
    exact pos_def_block_diagonal h.positive
  detIsUnit := by
    rw [det_blockDiagonal]
    exact IsUnit.prod_univ_iff.2 fun _ => h.detIsUnit

end

private theorem IsPrincipalPolarization.of_scaled_congruence (h : IsPrincipalPolarization j E) {F Γ : Matrix κ κ ℤ} {d : ℕ} (hd : d ≠ 0)
    (hΓ : Γ ∈ endomorphismRing j) (hF : IsUnit F.det) (alt : Fᵀ = -F) (e : d • F = Γᵀ * E * Γ) :
      IsPrincipalPolarization j F := by
  refine ⟨h.square, alt, ?_, hF⟩
  have hDetAux4 : Γ.det ≠ 0 := fun h0 => by
    have := congrArg det e
    rw [det_mul, h0, mul_zero, ← Nat.cast_smul_eq_nsmul ℤ, det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hd)) hF.ne_zero this
  have hinj : Function.Injective (Γ.map ((↑) : ℤ → ℝ)).mulVec := by
    refine mulVec_injective_of_det_ne_zero ?_
    rw [← Int.cast_det]
    exact Int.cast_ne_zero.2 hDetAux4
  have e' : (d : ℝ) • F.map ((↑) : ℤ → ℝ) = (Γ.map (↑))ᵀ * E.map (↑) * Γ.map (↑) := by
    ext a b
    have := congrArg (Int.cast : ℤ → ℝ) (congrFun₂ e a b)
    simpa [mul_apply] using this
  have hpos := (h.positive.conjTranspose_mul_mul_same hinj).smul
    (inv_pos.2 (Nat.cast_pos.2 hd.bot_lt : (0 : ℝ) < d))
  rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, mem_endomorphisms_iff_commute.1 hΓ,
    transpose_mul,
    mul_assoc jᵀ, mul_assoc jᵀ, ← e', Matrix.mul_smul,
      inv_smul_smul₀ (Nat.cast_ne_zero.2 hd)] at hpos

theorem FinitelyManyPolarizations.hermitian_finiteness_bound {ι : Type} [Fintype ι] [DecidableEq ι] (h : IsPrincipalPolarization j E)
    [StarRing (endomorphismRing j)]
    (hs : ∀ x : endomorphismRing j, E * (star x).1 = x.1ᵀ * E) (hN : FinitelyManyPolarizations (blockDiagonal fun _ : ι =>
      j) N) :
    HasEquivalentPair (endomorphismRing j) ι N := by
  intro q hq
  let Ψ : Matrix ι ι (endomorphismRing j) → Matrix (κ × ι) (κ × ι) ℤ :=
    fun x => flattenBlockMatrix (x.map (endomorphismRing j).subtype)
  have hP : IsPrincipalPolarization (blockDiagonal fun _ : ι => j) (blockDiagonal fun _ : ι => E) := h.blockDiagonal4
  set D : Matrix (κ × ι) (κ × ι) ℤ := blockDiagonal fun _ : ι => E with hD
  have hmul : ∀ x y, Ψ (x * y) = Ψ x * Ψ y :=
    fun x y => by simp only [Ψ, Matrix.map_mul, flatten_mul2]
  have hBase4 : Ψ 1 = 1 := by
    simp only [Ψ, Matrix.map_one _ (map_zero _) (map_one _)]
    exact (flatten_diagonal_eq_block_diagonal 1).trans blockDiagonal_one
  have hmem : ∀ x, Ψ x ∈ endomorphismRing (blockDiagonal fun _ : ι => j) :=
    fun x => flatten_mem_endomorphisms_iff.2 fun i k => (x i k).2
  have hStarEq : ∀ x, D * Ψ xᴴ = (Ψ x)ᵀ * D := fun x => by
    have e : (Ψ x)ᵀ = flattenBlockMatrix (of fun i k => (x k i).1ᵀ) := rfl
    rw [e, hD, ← flatten_diagonal_eq_block_diagonal, ← flatten_mul2, ← flatten_mul2]
    congr 1
    ext1 i k
    rw [diagonal_mul, mul_diagonal]
    exact hs (x k i)
  obtain ⟨a, b, hab, U, hU, e⟩ := hN (fun k => D * Ψ (q k)) fun k => by
    obtain ⟨hu, hh, d, γ, hd, e⟩ := hq k
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    refine hP.of_scaled_congruence hd (hmem γ) ?_ ?_ ?_
    · rw [det_mul]
      refine hP.detIsUnit.mul (IsUnit.of_mul_eq_one (Ψ y).det ?_)
      rw [← det_mul, ← hmul, hy, hBase4, det_one]
    · rw [transpose_mul, hP.alternating, Matrix.mul_neg, ← hStarEq, hh]
    · rw [← hStarEq, mul_assoc, ← hmul, ← e, ← mul_smul_comm]
      rfl
  obtain ⟨M, rfl⟩ := flatten_bijective.2 U
  let u : Matrix ι ι (endomorphismRing j) := of fun i k => ⟨M i k, flatten_mem_endomorphisms_iff.1 hU i k⟩
  refine ⟨a, b, hab, u, ?_⟩
  rw [show flattenBlockMatrix M = Ψ u from rfl, ← mul_assoc, ← hStarEq, mul_assoc, mul_assoc, ← hmul, ← hmul,
    ((isUnit_iff_isUnit_det D).2 hP.detIsUnit).mul_right_inj, ← mul_assoc] at e
  exact map_injective Subtype.val_injective (flatten_bijective.1 e)

end Reduction24

namespace Reduction24

open Matrix EndomorphismBounds

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {N : ℕ}

private theorem mem_endomorphisms_iff_mul_eq {x : Matrix κ κ ℤ} :
    x ∈ endomorphismRing j ↔ j * x.map ((↑) : ℤ → ℝ) = x.map ((↑) : ℤ → ℝ) * j := by
  simp [endomorphismRing, Subring.mem_centralizer_iff]

omit [DecidableEq κ] in
private theorem map_intCast_mul6 (x y : Matrix κ κ ℤ) :
    (x * y).map ((↑) : ℤ → ℝ) = x.map (↑) * y.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

private theorem IsPrincipalPolarization.transpose_mul_eq_neg_mul (h : IsPrincipalPolarization j E) :
    jᵀ * E.map ((↑) : ℤ → ℝ) = -(E.map ((↑) : ℤ → ℝ) * j) := by
  have h1 : (jᵀ * E.map ((↑) : ℤ → ℝ))ᵀ = jᵀ * E.map ((↑) : ℤ → ℝ) := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact h.positive.1
  have h2 : (E.map ((↑) : ℤ → ℝ))ᵀ = -E.map ((↑) : ℤ → ℝ) := by
    rw [← transpose_map, h.alternating]
    ext a b
    simp
  rw [← h1, transpose_mul, transpose_transpose, h2, Matrix.neg_mul]

omit [DecidableEq κ] in
private theorem cast_adjoint_identity {x s : Matrix κ κ ℤ} (hs : E * s = xᵀ * E) :
    E.map ((↑) : ℤ → ℝ) * s.map (↑) = (x.map ((↑) : ℤ → ℝ))ᵀ * E.map (↑) := by
  rw [← map_intCast_mul6, hs, map_intCast_mul6, transpose_map]

private theorem IsPrincipalPolarization.exists_adjoint_endomorphism (h : IsPrincipalPolarization j E) (x : endomorphismRing j) :
    ∃ s : endomorphismRing j, E * s.1 = x.1ᵀ * E := by
  have hs : E * (E⁻¹ * (x.1ᵀ * E)) = x.1ᵀ * E := mul_nonsing_inv_cancel_left _ _ h.detIsUnit
  refine ⟨⟨_, mem_endomorphisms_iff_mul_eq.2 ?_⟩, hs⟩
  have hE : IsUnit (E.map ((↑) : ℤ → ℝ)) :=
    ((isUnit_iff_isUnit_det E).2 h.detIsUnit).map (Int.castRingHom ℝ).mapMatrix
  have h1 := cast_adjoint_identity hs
  have h2 := congrArg transpose (mem_endomorphisms_iff_mul_eq.1 x.2)
  have h3 : E.map ((↑) : ℤ → ℝ) * j = -(jᵀ * E.map (↑)) := by rw [h.transpose_mul_eq_neg_mul, neg_neg]
  rw [transpose_mul, transpose_mul] at h2
  refine hE.mul_left_cancel ?_
  generalize (E⁻¹ * (x.1ᵀ * E)).map ((↑) : ℤ → ℝ) = S at h1 ⊢
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc _ _ j, h3, Matrix.neg_mul,
    Matrix.mul_assoc, h1,
    Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2]

theorem IsPrincipalPolarization.exists_adjoint_star_ring (h : IsPrincipalPolarization j E) :
    ∃ _ : StarRing (endomorphismRing j), ∀ x : endomorphismRing j, E * (star x).1 = x.1ᵀ * E := by
  have hE : IsUnit E := (isUnit_iff_isUnit_det E).2 h.detIsUnit
  choose s hs using h.exists_adjoint_endomorphism
  have ext : ∀ x y : endomorphismRing j, E * x.1 = E * y.1 → x = y :=
    fun x y e => Subtype.ext (hE.mul_left_cancel e)
  refine ⟨{ star := s, star_involutive := fun x => ext _ _ ?_, star_mul := fun x y => ext _ _ ?_,
            star_add := fun x y => ext _ _ ?_ }, hs⟩
  · have e := congrArg transpose (hs x)
    rw [transpose_mul, transpose_mul, transpose_transpose, h.alternating, Matrix.mul_neg,
      Matrix.neg_mul,
      neg_inj] at e
    exact (hs _).trans e
  · change E * (s (x * y)).1 = E * ((s y).1 * (s x).1)
    rw [hs, ← Matrix.mul_assoc, hs, Matrix.mul_assoc, hs, ← Matrix.mul_assoc, ← transpose_mul,
      Subring.coe_mul]
  · change E * (s (x + y)).1 = E * ((s x).1 + (s y).1)
    rw [hs, Matrix.mul_add, hs, hs, ← Matrix.add_mul, ← transpose_add, Subring.coe_add]

omit [DecidableEq κ] in
private theorem trace_transpose_mul_self_eq_sum_sq (A : Matrix κ κ ℝ) :
    (Aᵀ * A).trace = ∑ b, ∑ a, A a b ^ 2 := by
  simp [trace, Matrix.mul_apply, sq]

omit [DecidableEq κ] in
private theorem trace_gram_mul_le (A B : Matrix κ κ ℝ) :
    ((A * B)ᵀ * (A * B)).trace ≤ (Aᵀ * A).trace * (Bᵀ * B).trace := by
  rw [trace_transpose_mul_self_eq_sum_sq, trace_transpose_mul_self_eq_sum_sq, trace_transpose_mul_self_eq_sum_sq,
    Finset.sum_comm (f := fun b a =>
    A a b ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _

open scoped MatrixOrder in
private theorem IsPrincipalPolarization.exists_injective_positive_trace (h : IsPrincipalPolarization j E) [StarRing (endomorphismRing j)]
    (hs : ∀ x : endomorphismRing j, E * (star x).1 = x.1ᵀ * E) :
    ∃ φ : endomorphismRing j →+* Matrix κ κ ℝ, Function.Injective φ ∧
      ∀ x, (((star x * x).1.trace : ℤ) : ℝ) = ((φ x)ᵀ * φ x).trace := by
  obtain ⟨C, ⟨C, rfl⟩, hC⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp h.positive.isStrictlyPositive
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hC
  let ψ : endomorphismRing j →+* Matrix κ κ ℝ := (Int.castRingHom ℝ).mapMatrix.comp (endomorphismRing j).subtype
  let φ : endomorphismRing j →+* Matrix κ κ ℝ :=
    (MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct C)).comp ψ
  have hφ : ∀ x, φ x = C.1 * x.1.map ((↑) : ℤ → ℝ) * (C⁻¹).1 := fun x => rfl
  have hStepError : ∀ x, (φ x).trace = ((x.1.trace : ℤ) : ℝ) := fun x => by
    rw [hφ, trace_units_conj]
    simp [trace]
  have hStarEq : ∀ x, φ (star x) = (φ x)ᵀ := fun x => by
    have h1 : C.1ᵀ * C.1 * (star x).1.map ((↑) : ℤ → ℝ) = (x.1.map ((↑) : ℤ → ℝ))ᵀ *
      (C.1ᵀ * C.1) := by
      rw [← hC, h.transpose_mul_eq_neg_mul, Matrix.neg_mul, Matrix.mul_assoc, mem_endomorphisms_iff_mul_eq.1 (star x).2,
        ← Matrix.mul_assoc,
        cast_adjoint_identity (hs x), Matrix.mul_neg, Matrix.mul_assoc]
    have h2 : (C⁻¹).1ᵀ * C.1ᵀ = 1 := by rw [← transpose_mul, Units.mul_inv, transpose_one]
    rw [hφ, hφ, transpose_mul, transpose_mul, ← Matrix.one_mul (C.1 * _ * _), ← h2]
    calc _ = (C⁻¹).1ᵀ * (C.1ᵀ * C.1 * (star x).1.map ((↑) : ℤ → ℝ)) * (C⁻¹).1 := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]; simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  refine ⟨φ, fun x y e => ?_, fun x => by rw [← hStarEq, ← map_mul, hStepError]⟩
  rw [hφ, hφ, Units.mul_left_inj, Units.mul_right_inj] at e
  exact Subtype.ext (Matrix.map_injective Int.cast_injective e)

theorem IsPrincipalPolarization.is_positive_submultiplicative_trace (h : IsPrincipalPolarization j E) [StarRing (endomorphismRing j)]
    (hs : ∀ x : endomorphismRing j, E * (star x).1 = x.1ᵀ * E) :
    IsPositiveSubmultiplicativeTrace ((traceAddMonoidHom κ ℤ).comp (endomorphismRing j).subtype.toAddMonoidHom) := by
  obtain ⟨φ, hφ, hτ⟩ := h.exists_injective_positive_trace hs
  refine ⟨fun x y => trace_mul_comm x.1 y.1, fun x hx => ?_, fun x y => ?_⟩
  · have h0 : φ x ≠ 0 := fun e => hx (hφ (e.trans (map_zero φ).symm))
    have h1 : 0 ≤ ((φ x)ᵀ * φ x).trace := by
      rw [trace_transpose_mul_self_eq_sum_sq]
      positivity
    have h2 : ((φ x)ᵀ * φ x).trace ≠ 0 := fun e => h0 (by
      rwa [← conjTranspose_eq_transpose_of_trivial, trace_conjTranspose_mul_self_eq_zero_iff] at e)
    have h3 := h1.lt_of_ne' h2
    rw [← hτ] at h3
    exact_mod_cast h3
  · have h3 := trace_gram_mul_le (φ x) (φ y)
    rw [← map_mul, ← hτ, ← hτ, ← hτ] at h3
    exact_mod_cast h3

end Reduction24
