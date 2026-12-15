/- Reading edition
Constructs Witt character factors from nilpotent parameters and iteratively removes linear
terms to factor characters with bounded slot degrees into Frobenius-indexed products.
-/

module
public import P.CoordinateModels.W.WittExponentialCoefficientIdentities
public import P.CoordinateModels.T.TruncatedWittCharacterSeries
import P.CoordinateModels.F.FrobeniusDescentForExponentials
import P.CoordinateModels.G.GradedExponentialPolynomialStructure

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p dep) in
def branchSelector (c : ℕ → ℕ) {A : Type} [CommRing A] (l : ι) (i : ℕ) (ν : A) : CoordPolynomial A dep :=
  wittCharacterSeries c (dep l) (CoordinateFamily.iterateFrobenius2 (fun _ => i) (wittVariables p dep A) l) (C ν)

section wittCharacterSeries
variable {c : ℕ → ℕ} {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S} {ν : S}

omit [Fact p.Prime] in
private theorem witt_series_eq_of_coeff_eq (h : ∀ k < n, ξ.coeff k = η.coeff k) : wittCharacterSeries c n ξ ν =
    wittCharacterSeries c n η ν :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

private theorem truncated_series_at_zero (hc : c 0 = 1) (n : ℕ) : ∑ i ∈ Finset.range (p ^ n), (c i : S) * 0 ^ i = 1 := by
  rw [Finset.sum_eq_single 0 (fun i _ hi => by rw [zero_pow hi, mul_zero])
    fun h => absurd (Finset.mem_range.2 (Nat.pow_pos (Fact.out : p.Prime).pos)) h, hc]
  simp

private theorem witt_series_eq_one_of_terms_zero (hc : c 0 = 1) (h : ∀ k, ξ.coeff k * ν ^ p ^ k = 0) : wittCharacterSeries c n ξ ν = 1 :=
  Finset.prod_eq_one fun k _ => by rw [h k, truncated_series_at_zero hc]

private theorem witt_series_pow_eq_one (hc : c 0 = 1) (hp : (p : S) = 0) (hν : ν ^ p ^ n =
    0) : wittCharacterSeries c n ξ ν ^ p ^ n = 1 := by
  have h : ν ∣ wittCharacterSeries c n ξ ν - 1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_witt_character_series,
      witt_series_eq_one_of_terms_zero hc, sub_self]
    intro k
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ν),
      zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne', mul_zero]
  obtain ⟨u, hu⟩ := h
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) 1 (ν * u) n
  rw [eq_add_of_sub_eq' hu, hr, mul_pow, hν, hp]
  simp

end wittCharacterSeries

section fac
variable {c : ℕ → ℕ} {A : Type} [CommRing A]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem witt_variables_coeff_coord (l : ι) (k : ℕ) (h : k < dep l) : (wittVariables p dep A l).coeff k =
    X (GradedExponentials.coord3 l k h) :=
  GradedExponentials.witt_variables_coeff_eq_X (GradedExponentials.coord3 l k h)

omit [Fintype ι] [DecidableEq ι] in
private theorem ev_branch_selector (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) {S : Type} [CommRing S] [Algebra A S]
    (z : CoordinateFamily p ι S) :
    ev A dep z (branchSelector p dep c l i ν) = wittCharacterSeries c (dep l) (CoordinateFamily.iterateFrobenius2
        (fun _ => i) z l) (algebraMap A S ν) := by
  have h := map_witt_character_series c (dep l) (ev A dep z : CoordPolynomial A dep →+* S)
      (CoordinateFamily.iterateFrobenius2 (fun _ => i) (wittVariables p dep A) l) (C ν)
  have hC : (ev A dep z : CoordPolynomial A dep →+* S) (C ν) = algebraMap A S ν := (ev A dep z).commutes ν
  rw [hC] at h
  refine h.trans (witt_series_eq_of_coeff_eq fun k hk => ?_)
  rw [WittVector.map_coeff, GradedExponentials.iterateFrobenius_coeff (GradedExponentials.natCast_p_eq_zero_of_algebra hp _),
      GradedExponentials.iterateFrobenius_coeff (GradedExponentials.natCast_p_eq_zero_of_algebra hp _),
    map_pow, witt_variables_coeff_coord l k hk, RingHom.coe_coe, ev_X]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem branch_selector_eq_prod_sum (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    branchSelector p dep c l i ν = ∏ k : Fin (dep l), ∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (GradedExponentials.coord3 l k k.2) (p ^ i * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j) := by
  rw [branchSelector, wittCharacterSeries, Finset.prod_range]
  refine Finset.prod_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [GradedExponentials.iterateFrobenius_coeff (GradedExponentials.natCast_p_eq_zero_of_algebra hp _),
      witt_variables_coeff_coord l k k.2, ← C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, map_natCast]
  ring

omit [Fintype ι] in
private theorem branch_selector_mem_graded {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A] {Φ : (ι → ℕ) → σ}
    [SetLike.GradedMonoid Φ] (hp : (p : A) = 0) {l : ι} {i : ℕ} {ν : A} (hν : ν ∈ Φ (Pi.single l (p ^ i))) :
    branchSelector p dep c l i ν ∈ GradedExponentials.EquivariantBasisChanges p dep Φ := by
  rw [branch_selector_eq_prod_sum hp]
  refine prod_mem fun k _ => sum_mem fun j _ => GradedExponentials.monomial_mem_gradedSubsemiring ?_
  have e : slotDegree p (Finsupp.single (GradedExponentials.coord3 l k k.2) (p ^ i * j)) =
      (p ^ (k : ℕ) * j) • (Pi.single l (p ^ i) : ι → ℕ) := by
    rw [GradedExponentials.slotDegree_single_coord, ← Pi.single_smul, smul_eq_mul]
    congr 1
    ring
  rw [e, ← nsmul_eq_mul, ← pow_mul]
  exact nsmul_mem (SetLike.pow_mem_graded _ hν) _

omit [Fintype ι] [DecidableEq ι] in
private theorem branch_selector_pow_eq_one (hc : c 0 = 1) (hp : (p : A) = 0) (l : ι) (i : ℕ) {ν : A} (hν : ν ^ p ^ dep l = 0) :
    branchSelector p dep c l i ν ^ p ^ dep l = 1 :=
  witt_series_pow_eq_one hc (GradedExponentials.natCast_p_eq_zero_of_algebra hp _) (by rw [← map_pow, hν, map_zero])

omit [Fintype ι] [DecidableEq ι] in
private theorem expand_branch_selector (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    expand p (branchSelector p dep c l i ν) = branchSelector p dep c l (i + 1) ν := by
  rw [← ev_witt_variables (p := p) (expand p _), ← GradedExponentials.ev_frobenius_eq_ev_expand hp, ev_branch_selector hp]
  rfl

omit [Fintype ι] in
private theorem branch_selector_linear_coeff (hc : IsWittCharacterSequence p c) (hp : (p : A) = 0) (l : ι) (ν : A) (v : CoordIndex dep) :
    (branchSelector p dep c l 0 ν).coeff (Finsupp.single v 1) = if v.1.1 = l then ν ^ p ^ v.1.2 else 0 := by
  have hconst : ∀ k : Fin (dep l), constantCoeff (∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (GradedExponentials.coord3 l k k.2) (p ^ 0 * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j)) = 1 := fun k => by
    rw [map_sum, ← truncated_series_at_zero (p := p) hc.zero (dep l)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · simp [constantCoeff_monomial, hj]
  have hLinearCoeff2 : ∀ k : Fin (dep l), (∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (GradedExponentials.coord3 l k k.2) (p ^ 0 * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j) :
          CoordPolynomial A dep).coeff
        (Finsupp.single v 1) = if GradedExponentials.coord3 l k k.2 = v then ν ^ p ^ (k : ℕ) else 0 := fun k => by
    have h1 : 1 ∈ Finset.range (p ^ dep l) :=
      Finset.mem_range.2 (Nat.one_lt_pow k.pos.ne' (Fact.out : p.Prime).one_lt)
    rw [coeff_sum, Finset.sum_eq_single_of_mem 1 h1]
    · simp [coeff_monomial, hc.one, Finsupp.single_left_inj]
    · intro j _ hj
      simp [coeff_monomial, Finsupp.single_eq_single_iff, hj]
  rw [branch_selector_eq_prod_sum hp, GradedExponentials.prod_coeff_single_one v _ fun k _ => hconst k,
      Finset.sum_congr rfl fun k _ => hLinearCoeff2 k]
  obtain ⟨⟨l', k'⟩, hJMem2⟩ := v
  split_ifs with h
  · obtain rfl : l' = l := h
    rw [Finset.sum_eq_single_of_mem ⟨k', hJMem2⟩ (Finset.mem_univ _)]
    · exact ite_eq_left rfl
    · exact fun k _ hk => ite_eq_right fun e => hk (Fin.ext (congrArg (fun u : CoordIndex dep => u.1.2) e))
  · exact Finset.sum_eq_zero fun k _ => ite_eq_right fun e => h (congrArg (fun u : CoordIndex dep => u.1.1) e).symm

end fac

theorem is_witt_character_branch_selector {c : ℕ → ℕ} (hc : IsWittCharacterSequence p c) {A : Type} [CommRing A]
    (hp : (p : A) = 0) (l : ι) (i : ℕ) {ν : A}
    (hν : ν ^ p ^ dep l = 0) : IsWittExponential p (branchSelector p dep c l i ν) := by
  refine ⟨?_, fun S _ _ x y => ?_⟩
  · rw [← ev_zero_eq_constant_coeff (p := p), ev_branch_selector hp]
    refine witt_series_eq_one_of_terms_zero hc.zero fun k => ?_
    rw [GradedExponentials.iterateFrobenius_coeff hp, Pi.zero_apply, WittVector.zero_coeff,
      zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne', zero_mul]
  · rw [ev_branch_selector hp, ev_branch_selector hp, ev_branch_selector hp, GradedExponentials.iterateFrobenius_add, Pi.add_apply]
    exact hc.add S (GradedExponentials.natCast_p_eq_zero_of_algebra hp S) _ _ (by rw [← map_pow, hν, map_zero]) _ _

theorem branch_selector_coeff_form (c : ℕ → ℕ) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) (I : WittMultiIndex dep)
    (hI : (branchSelector p dep c l i ν).coeff I ≠ 0) :
    ∃ s z : ℕ, slotDegree p I = Pi.single l (p ^ i * s) ∧ (branchSelector p dep c l i ν).coeff I = z * ν ^ s := by
  have hν : ν ∈ GradedExponentials.powerGrading (Pi.single l (p ^ i)) ν (Pi.single l (p ^ i)) :=
    AddSubmonoid.subset_closure ⟨1, (one_smul _ _).symm, (pow_one _).symm⟩
  have h0 : (Pi.single l (p ^ i) : ι → ℕ) ≠ 0 :=
    Pi.single_ne_zero_iff.2 (Nat.pow_pos (Fact.out : p.Prime).pos).ne'
  obtain ⟨s, z, hs, hz⟩ := GradedExponentials.exists_eq_mul_pow_of_mem_powerGrading h0 (branch_selector_mem_graded hp hν I) hI
  exact ⟨s, z, by rw [hs, ← Pi.single_smul, smul_eq_mul, mul_comm], hz⟩

theorem IsWittExponential.exists_expand_of_linear_coeff_zero {A : Type} [CommRing A] (hp : (p : A) = 0) {T :
    CoordPolynomial A dep} (h : IsWittExponential p T)
    (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) : ∃ T' : CoordPolynomial A dep, IsWittExponential p T' ∧ expand p T' = T :=
  GradedExponentials.exists_expand_of_linear_coeff_zero hp h h1

private theorem IsWittExponential.exists_first_branch_factorization {c : ℕ → ℕ} (hc : IsWittCharacterSequence p c)
    (K : Type) [CommRing K] {A : Type} [CommRing A]
    [Algebra K A] (hp : (p : A) = 0) {T : CoordPolynomial A dep} (h : IsWittExponential p T) :
    ∃ (ν : ι → A) (T' : CoordPolynomial A dep), (∀ l, ν l ∈ coeffSpan p K T (Pi.single l (p ^ 0))) ∧ (∀ l, ν l ^ p ^ dep l = 0) ∧
      IsWittExponential p T' ∧ (∀ I, T'.coeff I ∈ coeffSpan p K T (p • slotDegree p I)) ∧
      T = expand p T' * ∏ l, branchSelector p dep c l 0 (ν l) := by
  have := GradedExponentials.coeffSpan_gradedMonoid K h
  let ν : ι → A := fun l => if h0 : 0 < dep l then T.coeff (Finsupp.single (GradedExponentials.coord3 l 0 h0) 1) else 0
  have hmem : ∀ l, ν l ∈ coeffSpan p K T (Pi.single l (p ^ 0)) := fun l => by
    simp only [ν]
    split_ifs with h0
    · have := GradedExponentials.coeff_mem_coeffSpan (p := p) K T (Finsupp.single (GradedExponentials.coord3 l 0 h0) 1)
      rwa [GradedExponentials.slotDegree_single_coord, one_mul] at this
    · exact zero_mem _
  have hnil : ∀ l, ν l ^ p ^ dep l = 0 := fun l => by
    simp only [ν]
    split_ifs with h0
    · exact GradedExponentials.linear_coeff_pow_nilpotent hp h l h0
    · exact zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne'
  have hfac : ∀ l, IsWittExponential p (branchSelector p dep c l 0 (ν l)) := fun l => is_witt_character_branch_selector hc hp l 0 (hnil l)
  set G : CoordPolynomial A dep := ∏ l, branchSelector p dep c l 0 (ν l) with hG
  have hLinearCoeff : ∀ v, G.coeff (Finsupp.single v 1) = T.coeff (Finsupp.single v 1) := fun v => by
    have h0 : 0 < dep v.1.1 := Nat.zero_lt_of_lt v.2
    rw [hG, GradedExponentials.prod_coeff_single_one v _ fun l _ => (hfac l).zero,
      Finset.sum_congr rfl fun l _ => branch_selector_linear_coeff hc hp l (ν l) v, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ _)]
    simp only [ν, dite_eq_left h0]
    exact (GradedExponentials.linear_coeff_eq_pow hp h v.1.1 h0 v.1.2 v.2).symm
  have hConstCoeff : constantCoeff G = 1 := by rw [hG, map_prod, Finset.prod_eq_one fun l _ => (hfac l).zero]
  let H : CoordPolynomial A dep := ∏ l, branchSelector p dep c l 0 (ν l) ^ (p ^ dep l - 1)
  have hHG : H * G = 1 := by
    rw [hG, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun l _ => ?_
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pow_pos (Fact.out : p.Prime).pos), branch_selector_pow_eq_one hc.zero hp l 0 (hnil l)]
  have hT : T * H * G = T := by rw [mul_assoc, hHG, mul_one]
  have hMem : IsWittExponential p (T * H) :=
    (GradedExponentials.exponentialSubmonoid p dep A).mul_mem h (prod_mem fun l _ =>
        pow_mem (GradedExponentials.mem_exponentialSubmonoid_iff.2 (hfac l)) _)
  have hiso : T * H ∈ GradedExponentials.EquivariantBasisChanges p dep (coeffSpan p K T) :=
    (GradedExponentials.EquivariantBasisChanges p dep _).mul_mem (GradedExponentials.coeff_mem_coeffSpan K T)
        (prod_mem fun l _ => pow_mem (branch_selector_mem_graded hp (hmem l)) _)
  have hLinearCoeff2 : ∀ v, (T * H).coeff (Finsupp.single v 1) = 0 := fun v => by
    have := GradedExponentials.coeff_mul_single_one v (T * H) G
    rw [hT, hConstCoeff, hMem.zero, mul_one, one_mul, hLinearCoeff] at this
    exact left_eq_add.1 (this.trans (add_comm _ _))
  obtain ⟨T', hT', e⟩ := hMem.exists_expand_of_linear_coeff_zero hp hLinearCoeff2
  refine ⟨ν, T', hmem, hnil, hT', fun I => ?_, by rw [e, hT]⟩
  rw [← coeff_expand_smul p (Fact.out : p.Prime).ne_zero, e, ← GradedExponentials.slotDegree_nsmul]
  exact hiso _

theorem IsWittExponential.exists_restricted_action {c : ℕ → ℕ} (hc : IsWittCharacterSequence p c) (K : Type)
    [Field K] [CharP K p] {A : Type} [CommRing A]
    [Algebra K A] {T : CoordPolynomial A dep} (h : IsWittExponential p T) (M : ℕ) (hM : ∀ I l, p ^ M ≤ slotDegree p I l → T.coeff I = 0) :
    ∃ ν : ι → ℕ → A, (∀ l i, ν l i ∈ coeffSpan p K T (Pi.single l (p ^ i))) ∧ (∀ l i, ν l i ^ p ^ dep l = 0) ∧
      T = ∏ l, ∏ i ∈ Finset.range M, branchSelector p dep c l i (ν l i) := by
  have hp : (p : A) = 0 := GradedExponentials.natCast_p_eq_zero_of_algebra (CharP.cast_eq_zero K p) A
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  induction M generalizing T with
  | zero =>
    refine ⟨0, fun _ _ => zero_mem _, fun l _ => zero_pow (Nat.pow_pos hp0).ne', ?_⟩
    simp only [Finset.range_zero, Finset.prod_empty, Finset.prod_const_one]
    ext I
    rw [coeff_one]
    split_ifs with hI
    · exact hI ▸ h.zero
    · obtain ⟨l, hl⟩ := GradedExponentials.exists_one_le_slotDegree hp0 (Ne.symm hI)
      exact hM I l (by rwa [pow_zero])
  | succ M ih =>
    obtain ⟨hTSpec, T', hmem, hnil, hT', hcoeff, e⟩ := h.exists_first_branch_factorization hc K hp
    have hle : ∀ w, coeffSpan p K T' w ≤ coeffSpan p K T (p • w) := fun w => Submodule.span_le.2 <| by
      rintro _ ⟨I, rfl, rfl⟩
      exact hcoeff I
    have hM' : ∀ I l, p ^ M ≤ slotDegree p I l → T'.coeff I = 0 := fun I l hl => by
      have : coeffSpan p K T (p • slotDegree p I) ≤ ⊥ := Submodule.span_le.2 <| by
        rintro _ ⟨J, hJMem, rfl⟩
        refine hM J l ?_
        rw [hJMem, pow_succ', Pi.smul_apply, smul_eq_mul]
        exact Nat.mul_le_mul_left p hl
      exact this (hcoeff I)
    obtain ⟨ν, hν, hNuBound2, e'⟩ := ih hT' hM'
    refine ⟨fun l i => Nat.casesOn i (hTSpec l) (ν l), fun l i => ?_, fun l i => ?_, ?_⟩
    · cases i with
      | zero => exact hmem l
      | succ i =>
        have := hle _ (hν l i)
        rwa [← Pi.single_smul, smul_eq_mul, ← pow_succ'] at this
    · cases i with
      | zero => exact hnil l
      | succ i => exact hNuBound2 l i
    · rw [e, e', map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [Finset.prod_range_succ', map_prod, Finset.prod_congr rfl fun i _ => expand_branch_selector hp l i (ν l i)]
      rfl

variable (p dep) in
def integerCharacterPolynomial (c : ℕ → ℕ) (K : Type) [CommRing K] (z : ι → ℤ) : CoordPolynomial K dep :=
  ∏ β : CoordIndex dep, wittCharacterSeries c (dep β.1.1) (integerWittPoint p (CoordPolynomial K dep) z β.1.1) (X β)

end AuxiliaryTheory.CoordinateModels.WittPolynomials
