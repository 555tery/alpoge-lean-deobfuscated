/- Reading edition
Builds scaled monic polynomials with bounded coefficients killing scaled algebraic
elements, and combines growth estimates to produce a bounded specializing minimal
polynomial with numerator and denominator data.
-/

module
public import P.Arithmetic.A.AlgebraicAdjoinSpecialization
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12.SpecializationChart
open MvPolynomial ArithmeticCore.V.Vojta

namespace PrimitiveChart

section Bounds
variable {σ : Type}

theorem bounded_mono {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P P).1 h hP

theorem bounded_const {g : ℕ} {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) : Bounded2 g (C m : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ g g 0 0).2.2.2.1 m hm

theorem bounded_const_nat_pow {N e b : ℕ} (h : N ^ e ≤ b) : Bounded2 b (C ((N : ℤ) ^ e) : MvPolynomial σ ℤ) := by
  refine bounded_const ?_
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  exact h.trans (Nat.lt_two_pow_self).le

theorem bounded_one (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  have h := bounded_const (σ := σ) (g := g) (m := 1) (by simpa using Nat.one_le_two_pow)
  rwa [C_1] at h

theorem bounded_zero (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) := (polynomial_bound_properties2 σ σ g g 0 0).2.1

theorem bounded_neg2 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) : Bounded2 g (-P) :=
  (polynomial_bound_properties2 σ σ g g P P).2.2.2.2.1 hP

theorem bounded_mul48 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  (polynomial_bound_properties2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem bounded_pow {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (k : ℕ) : Bounded2 (k * g) (P ^ k) :=
  (polynomial_bound_properties2 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

end Bounds

theorem alg_of_size_mono {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, bounded_mono h hb, he⟩

theorem graded_family_mono2 {E : IndependentParameterField} {ι : Type} [Fintype ι] {w : ι → E.K} {g g' : ℕ} (h : g ≤ g') (hw : E.StructuralData g w) :
    E.StructuralData g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => alg_of_size_mono h (hw.2.2 l)⟩

theorem alg_of_size_aeval2 {G : ℕ → ℕ} (hS : TranscendenceBasisAlgSize G) (E : IndependentParameterField) {ι : Type} (w : ι → E.K) {g' : ℕ}
    (hw : ∀ l, AlgOfSize2 g' E.y (w l)) {q : MvPolynomial ι ℤ} (hq : Bounded2 g' q) :
    AlgOfSize2 (G g') E.y (aeval w q) :=
  (hS.1.2.1 E g' ι).1 w _ hw ⟨q, 1, hq, bounded_one g', by simp, by simp⟩

theorem aeval_aeval8 {K ι σ : Type} [CommRing K] (w : ι → K) (base : σ → MvPolynomial ι ℤ)
    (Q : MvPolynomial σ ℤ) : aeval w (aeval base Q) = aeval (fun j => aeval w (base j)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P j hP => simp only [map_mul, hP, aeval_X]

theorem aeval_eval2_comp {K ι σ : Type} [CommRing K] (w : ι → K) (base : σ → MvPolynomial ι ℤ)
    (x : MvPolynomial ι ℤ) (q : Polynomial (MvPolynomial σ ℤ)) :
    aeval w (q.eval₂ (aeval base).toRingHom x) =
      q.eval₂ (aeval fun j => aeval w (base j)).toRingHom (aeval w x) := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow]
  congr 1
  exact aeval_aeval8 w base _

theorem aeval_mem_rational_adjoin {K ι : Type} [Field K] [CharZero K] (c : ι → K) (Q : MvPolynomial ι ℤ) :
    aeval c Q ∈ rationalAdjoin c := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ a
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P j hP => rw [map_mul, aeval_X]; exact mul_mem hP (Algebra.subset_adjoin ⟨j, rfl⟩)

section Evaluation5
variable {σ : Type}

def scaledMonicPoly (D N : ℕ) (A : Fin D → MvPolynomial σ ℤ) : Polynomial (MvPolynomial σ ℤ) :=
  Polynomial.X ^ D - ∑ i : Fin D, Polynomial.C (C ((N : ℤ) ^ (D - 1 - (i : ℕ))) * A i) * Polynomial.X ^ (i : ℕ)

theorem scaledMonicPoly_monic_natDegree (D N : ℕ) (A : Fin D → MvPolynomial σ ℤ) :
    (scaledMonicPoly D N A).Monic ∧ (scaledMonicPoly D N A).natDegree = D := by
  have hlt : (∑ i : Fin D, Polynomial.C (C ((N : ℤ) ^ (D - 1 - (i : ℕ))) * A i) *
      Polynomial.X ^ (i : ℕ)).degree < (Polynomial.X ^ D : Polynomial (MvPolynomial σ ℤ)).degree := by
    rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_sum_fin_lt _
  refine ⟨(Polynomial.monic_X_pow D).sub_of_left hlt, ?_⟩
  apply Polynomial.natDegree_eq_of_degree_eq_some
  rw [scaledMonicPoly, Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]

theorem bounded_scaledMonicPoly_coeff {D N b : ℕ} {A : Fin D → MvPolynomial σ ℤ}
    (hA : ∀ i : Fin D, Bounded2 b (C ((N : ℤ) ^ (D - 1 - (i : ℕ))) * A i)) (k : ℕ) :
    Bounded2 b ((scaledMonicPoly D N A).coeff k) := by
  rw [scaledMonicPoly, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < D
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun j _ hj => by simp only [ite_eq_right_iff]; intro h; exact absurd (Fin.ext h.symm) hj)
      (by simp)]
    have hFactorD : k ≠ D := by omega
    simp only [hFactorD, ↓reduceIte, zero_sub]
    exact bounded_neg2 (hA ⟨k, hk⟩)
  · rw [Finset.sum_eq_zero (fun j _ => by simp only [ite_eq_right_iff]; intro h; omega), sub_zero]
    split_ifs
    · exact bounded_one b
    · exact bounded_zero b

theorem scaledMonicPoly_eval_scaled_root {K : Type} [CommRing K] (φ : MvPolynomial σ ℤ →+* K) {D N : ℕ} {A : Fin D → MvPolynomial σ ℤ}
    {a : Fin D → K} (hA : ∀ i, (N : K) * a i = φ (A i)) {p : K} (hp : p ^ D = ∑ i : Fin D, a i * p ^ (i : ℕ)) :
    (scaledMonicPoly D N A).eval₂ φ ((N : K) * p) = 0 := by
  have hC : ∀ e : ℕ, φ (C ((N : ℤ) ^ e)) = (N : K) ^ e := by
    intro e
    rw [map_pow C, map_pow φ, map_natCast C, map_natCast φ]
  have hPointwise : ∀ i : Fin D, φ (C ((N : ℤ) ^ (D - 1 - (i : ℕ))) * A i) * ((N : K) * p) ^ (i : ℕ) =
      (N : K) ^ D * (a i * p ^ (i : ℕ)) := by
    intro i
    rw [map_mul, hC, ← hA, mul_pow]
    have hD : (N : K) ^ D = (N : K) ^ (D - 1 - (i : ℕ)) * (N : K) * (N : K) ^ (i : ℕ) := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega
    rw [hD]
    ring
  rw [scaledMonicPoly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  rw [Finset.sum_congr rfl fun i _ => hPointwise i, ← Finset.mul_sum, ← hp, mul_pow, sub_self]

def homogenizeScale (e N : ℕ) (q : Polynomial (MvPolynomial σ ℤ)) : Polynomial (MvPolynomial σ ℤ) :=
  ∑ i ∈ Finset.range (e + 1), Polynomial.C (C ((N : ℤ) ^ (e - i)) * q.coeff i) * Polynomial.X ^ i

theorem homogenizeScale_eval {K : Type} [CommRing K] (φ : MvPolynomial σ ℤ →+* K) {e : ℕ} (N : ℕ)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : q.natDegree ≤ e) (x : K) :
    (homogenizeScale e N q).eval₂ φ ((N : K) * x) = (N : K) ^ e * q.eval₂ φ x := by
  rw [homogenizeScale, Polynomial.eval₂_finsetSum, Polynomial.eval₂_eq_sum_range' φ (Nat.lt_succ_of_le hq),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_pow C, map_pow φ,
    map_natCast C, map_natCast φ, mul_pow]
  have he : (N : K) ^ e = (N : K) ^ (e - i) * (N : K) ^ i := by
    rw [← pow_add]
    congr 1
    omega
  rw [he]
  ring

end Evaluation5
end PrimitiveChart

open PrimitiveChart in
theorem exists_bounded_specializing_minpoly (G : ℕ → ℕ) (hG : Good G) (hS : TranscendenceBasisAlgSize G) (hM : EquivariantFiltrationPair G) (E : IndependentParameterField) (g : ℕ) (ι : Type)
    [Fintype ι] (w : ι → E.K) (u : MvPolynomial ι ℤ) (hw : E.StructuralData g w) (hu : Bounded2 g u)
    (hζ : IsAlgebraic ℚ (aeval w u)) (M : ImportedModel (G g) w) :
    ∃ (N : ℕ) (W : Polynomial (MvPolynomial (Option (Fin M.dim)) ℤ)) (den : MvPolynomial (Fin M.dim) ℤ)
      (num : ι → Polynomial (MvPolynomial (Fin M.dim) ℤ)),
      0 < N ∧ N ≤ G^[40] g ∧ UnivariateCoefficientBound (G^[40] g) W ∧ Bounded2 (G^[40] g) den ∧ den ≠ 0 ∧
      IsSpecializingMinimalPoly (aeval w u) (fun j => aeval w (M.base j)) ((N : E.K) * aeval w M.prim) W ∧
      ∀ l, aeval (fun j => aeval w (M.base j)) den * w l =
        (num l).eval₂ (aeval fun j => aeval w (M.base j)).toRingHom ((N : E.K) * aeval w M.prim) := by
  classical
  obtain ⟨hτ, -, hwl⟩ := hw
  obtain ⟨hdim, -, hbase, hprim, hnum, hMin2, hden⟩ := M.size
  have hg1 : g ≤ G g := (hG.lowerTail g).le
  have hw1 : ∀ l, AlgOfSize2 (G g) E.y (w l) := fun l => alg_of_size_mono hg1 (hwl l)
  set t : Fin M.dim → E.K := fun j => aeval w (M.base j) with ht
  set p : E.K := aeval w M.prim with hp
  set ζ : E.K := aeval w u with hZetaDef2
  have hqp : M.minimal.eval₂ (aeval t).toRingHom p = 0 := by
    have h := (M.minimal_dvd M.minimal).2 dvd_rfl
    rw [RingHom.mem_ker, aeval_eval2_comp] at h
    exact h
  obtain ⟨D, β, hD0, hDBound2, hβ, hSliceSumEq, hind⟩ := exists_minimal_relation_over_adjoin hζ M.indep M.minimal M.minimal_monic hqp
  have hGEq3 : D ≤ G g := hDBound2.trans hMin2.1
  have hβ' : ∀ i, β i ∈ gen (fun o : Option (Fin M.dim) => o.elim ζ t) :=
    fun i => IntermediateField.algebra_adjoin_le_adjoin ℚ _ (hβ i)
  have hcBound3 : ∀ o : Option (Fin M.dim), AlgOfSize2 (G^[2] g) E.y (o.elim ζ t) := by
    intro o
    cases o with
    | none => exact alg_of_size_aeval2 hS E w hw1 (bounded_mono hg1 hu)
    | some j => exact alg_of_size_aeval2 hS E w hw1 (hbase j)
  have hPowBound8 : ∀ i ≤ D, AlgOfSize2 (G^[3] g) E.y (p ^ i) := by
    intro i hi
    have hb : Bounded2 (G^[2] g) (M.prim ^ i) :=
      bounded_mono (hG.val_prod_le_add (i := 1) (hi.trans hGEq3) le_rfl) (bounded_pow hprim i)
    have h := alg_of_size_aeval2 hS E w (fun l => alg_of_size_mono (hG.le_growth_iterate 2 g) (hwl l)) hb
    rw [map_pow] at h
    exact h
  have hcF : E.StructuralData (G^[3] g) (fun o : Option (Fin M.dim) => o.elim ζ t) := by
    refine ⟨hτ.trans (hG.le_growth_iterate 3 g), ?_, fun o => alg_of_size_mono (hG.iterate_growth_le_tower (by norm_num) le_rfl) (hcBound3 o)⟩
    rw [Fintype.card_option, Fintype.card_fin]
    exact (Nat.succ_le_of_lt (lt_of_le_of_lt hdim (hG.lowerTail (G g)))).trans (hG.iterate_growth_le_tower (i := 2) (by norm_num) le_rfl)
  have hzAux6 : E.StructuralData (G^[3] g) (fun i : Fin D => p ^ (i : ℕ)) :=
    ⟨hτ.trans (hG.le_growth_iterate 3 g), by rw [Fintype.card_fin]; exact hGEq3.trans (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl),
      fun i => hPowBound8 i i.2.le⟩
  have hSpan : p ^ D ∈ Submodule.span (gen fun o : Option (Fin M.dim) => o.elim ζ t)
      (Set.range fun i : Fin D => p ^ (i : ℕ)) := by
    have h : p ^ D = ∑ i : Fin D, (⟨-β i, neg_mem (hβ' i)⟩ : gen fun o : Option (Fin M.dim) => o.elim ζ t) •
        p ^ (i : ℕ) := by
      rw [eq_neg_of_add_eq_zero_left hSliceSumEq, Finset.sum_range (fun i => β i * p ^ i), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change -(β i * p ^ (i : ℕ)) = (-β i) * p ^ (i : ℕ)
      ring
    rw [h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨a, ha, hpa⟩ := hS.1.2.2.2.2.2.1 E (G^[3] g) (Option (Fin M.dim)) (Fin D)
    (fun o : Option (Fin M.dim) => o.elim ζ t) (fun i : Fin D => p ^ (i : ℕ)) (p ^ D) hcF hzAux6 (hPowBound8 D le_rfl) hSpan
  have haBeta : ∀ j : Fin D, a j = -β j := by
    have h0 := hind (fun i => if h : i < D then a ⟨i, h⟩ + β i else 0)
      (fun i hi => by simp only [hi, ↓reduceDIte]; exact add_mem (ha _).1 (hβ' i)) (by
        rw [Finset.sum_range (fun i => (if h : i < D then a ⟨i, h⟩ + β i else 0) * p ^ i)]
        simp only [Fin.is_lt, ↓reduceDIte, Fin.eta, add_mul, Finset.sum_add_distrib]
        rw [← hpa, ← Finset.sum_range (fun i => β i * p ^ i)]
        exact hSliceSumEq)
    intro j
    have h := h0 j j.2
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta] at h
    exact eq_neg_of_add_eq_zero_left h
  have h1 : AlgOfSize2 (G^[2] g) E.y (1 : E.K) := by
    have h := alg_of_size_aeval2 hS E w hw1 (bounded_one (G g))
    rw [map_one] at h
    exact h
  have h0 : AlgOfSize2 (G^[2] g) E.y (0 : E.K) := by
    have h := alg_of_size_aeval2 hS E w hw1 (bounded_zero (G g))
    rw [map_zero] at h
    exact h
  have hTwentyFour : G^[2] g ≤ G^[4] g := hG.iterate_growth_le_tower (by norm_num) le_rfl
  have hPowLe16 : D ≤ G^[4] g := hGEq3.trans (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl)
  have hFamily6 : E.StructuralData (G^[4] g) (fun pair6 : Fin D × Fin D => if pair6.1 = pair6.2 then (1 : E.K) else 0) := by
    refine ⟨hτ.trans (hG.le_growth_iterate 4 g), ?_, fun pair6 => ?_⟩
    · rw [Fintype.card_prod, Fintype.card_fin]
      exact (hG.val_prod_le_add (i := 1) hGEq3 hGEq3).trans hTwentyFour
    · show AlgOfSize2 (G^[4] g) E.y (if pair6.1 = pair6.2 then (1 : E.K) else 0)
      split_ifs
      · exact alg_of_size_mono hTwentyFour h1
      · exact alg_of_size_mono hTwentyFour h0
  have haF : E.StructuralData (G^[4] g) a :=
    ⟨hτ.trans (hG.le_growth_iterate 4 g), by rw [Fintype.card_fin]; exact hPowLe16, fun j => (ha j).2⟩
  obtain ⟨N, A, hNBound, hNLeMul, hAStep, hControl⟩ := hM E (G^[4] g) (Option (Fin M.dim)) (Fin D) (Fin D)
    (fun o : Option (Fin M.dim) => o.elim ζ t) (fun pair6 : Fin D × Fin D => if pair6.1 = pair6.2 then (1 : E.K) else 0) a
    (graded_family_mono2 (hG.iterate_growth_le_tower (by norm_num) le_rfl) hcF) hFamily6 haF (by rw [Fintype.card_fin]; exact hPowLe16)
    ⟨fun j => ⟨-β j, neg_mem (hβ j)⟩, fun s => by simp [haBeta s]⟩
  have hA' : ∀ s, (N : E.K) * a s = (aeval fun o : Option (Fin M.dim) => o.elim ζ t).toRingHom (A s) := by
    intro s
    rw [hControl s]
    simp
  have hPowerBound2 : N ≤ G^[5] g := hNLeMul
  have hPowBound23 : ∀ e ≤ G^[5] g, N ^ e ≤ G^[6] g := fun e he => hG.twice_pow_le hPowerBound2 he
  have hDBound13 : D ≤ G^[5] g := hGEq3.trans (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl)
  have hLeGFifth : G g ≤ G^[5] g := hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl
  have hConstPowLe : ∀ x y, x ≤ G^[6] g → y ≤ G^[6] g → x + y ≤ G^[40] g :=
    fun x y hx hy => hG.up (hG.val_add_le hx hy) (by norm_num)
  obtain ⟨hWAux, hDense⟩ := scaledMonicPoly_monic_natDegree D N A
  refine ⟨N, scaledMonicPoly D N A, C ((N : ℤ) ^ G g) * M.den, fun l => homogenizeScale (G g) N (M.num l), hNBound,
    hG.up hPowerBound2 (by norm_num), ⟨?_, fun k => ?_⟩, ?_, ?_, ⟨hWAux, by rw [hDense]; exact hD0, ?_, ?_⟩, fun l => ?_⟩
  · rw [hDense]
    exact hGEq3.trans (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl)
  · refine bounded_scaledMonicPoly_coeff (fun i => ?_) k
    refine bounded_mono (hConstPowLe _ _ le_rfl le_rfl) (bounded_mul48 (bounded_const_nat_pow ?_) (bounded_mono ?_ (hAStep i)))
    · exact (Nat.pow_le_pow_right hNBound (by omega)).trans (hPowBound23 D hDBound13)
    · exact hG.iterate_growth_le_tower (i := 5) (by norm_num) le_rfl
  · refine bounded_mono (hConstPowLe _ _ le_rfl le_rfl) (bounded_mul48 (bounded_const_nat_pow (hPowBound23 _ hLeGFifth)) (bounded_mono ?_ hden))
    exact hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl
  · refine mul_ne_zero ?_ M.den_ne_zero
    rw [Ne, C_eq_zero]
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hNBound.ne')
  · exact scaledMonicPoly_eval_scaled_root _ hA' hpa
  · intro R hR hBezout2 k _ ω hω
    rw [hDense] at hR
    have hCoeffBound : ∀ i < D, aeval (fun o : Option (Fin M.dim) => o.elim ζ t) (R.coeff i) = 0 := by
      have h := hind (fun i => aeval (fun o : Option (Fin M.dim) => o.elim ζ t) (R.coeff i) * (N : E.K) ^ i)
        (fun i _ => mul_mem (IntermediateField.algebra_adjoin_le_adjoin ℚ _ (aeval_mem_rational_adjoin _ _))
          (pow_mem (natCast_mem _ N) i)) (by
          have hR' := hBezout2
          unfold evalAtParameters at hR'
          rw [Polynomial.eval₂_eq_sum_range' _ hR] at hR'
          rw [← hR']
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_pow]
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          ring)
      intro i hi
      exact (mul_eq_zero.1 (h i hi)).resolve_right (pow_ne_zero _ (Nat.cast_ne_zero.2 hNBound.ne'))
    refine Polynomial.ext fun i => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hi : i < D
    · exact spec_eq_zero_of_aeval_eq_zero hζ M.indep (hCoeffBound i hi) k ω hω
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  · have hdl := M.den_mul l
    rw [RingHom.mem_ker, map_sub, map_mul, aeval_aeval8, aeval_X, aeval_eval2_comp, sub_eq_zero] at hdl
    rw [homogenizeScale_eval _ N (hnum l).2.1 p, ← hdl, map_mul, aeval_C]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_pow, Int.cast_natCast]
    ring

end ArithmeticCore.Specialization12.SpecializationChart
