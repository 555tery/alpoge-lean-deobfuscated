/- Reading edition
Defines substitution of chosen elements into Witt coordinate polynomials and tracks graded
membership of images, proving coefficient bounds for products of truncated exponential
selectors and evaluating the product polynomial at integer Witt points.
-/

module
public import P.CoordinateModels.W.WittCharacterBranchFactorization
public import P.CoordinateModels.T.TruncatedDualAndReversedSlotDegree

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.TruncatedDuality
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
  {A : Type} [CommRing A] [Algebra K A] {T : CoordPolynomial A dep} {ν : ι → ℕ → A} {c : ℕ → ℕ}

variable (K dep) in
def gen (ν : ι → ℕ → A) : CoordPolynomial K dep →ₐ[K] A := aeval fun β => ν β.1.1 (reverseCoord β).1.2

omit [Fintype ι] [DecidableEq ι] in
theorem gen_X (β : CoordIndex dep) : gen dep K ν (X β) = ν β.1.1 (reverseCoord β).1.2 := aeval_X _ _

omit [Fintype ι] in
theorem one_mem_coeffSpan_zero (h : IsWittExponential p T) : (1 : A) ∈ coeffSpan p K T 0 :=
  Submodule.subset_span ⟨0, slot_degree_zero, h.zero.symm⟩

theorem pow_mem_coeffSpan (h : IsWittExponential p T) {x : A} {w : ι → ℕ} (hx : x ∈ coeffSpan p K T w) (s : ℕ) :
    x ^ s ∈ coeffSpan p K T (s • w) := by
  induction s with
  | zero => simpa using one_mem_coeffSpan_zero h
  | succ s ih => rw [pow_succ, succ_nsmul]; exact h.mul_mem2 K ih hx

theorem gen_monomial_mem_coeffSpan (h : IsWittExponential p T) (hν : ∀ l i, ν l i ∈ coeffSpan p K T (Pi.single l (p ^ i)))
    (a : WittMultiIndex dep) :
    gen dep K ν (monomial a 1) ∈ coeffSpan p K T (reversedSlotDegree p a) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [reversedSlotDegree_zero, monomial_zero', map_one, map_one]
    exact one_mem_coeffSpan_zero h
  | add a b ha hb =>
    rw [reversedSlotDegree_add, ← one_mul (1 : K), ← monomial_mul_monomial, map_mul]
    exact h.mul_mem2 K ha hb
  | single v s =>
    rw [reversedSlotDegree_single, ← X_pow_eq_monomial, map_pow, gen_X, mul_comm, ← smul_eq_mul, Pi.single_smul]
    exact pow_mem_coeffSpan h (hν _ _) s

variable (p K dep ν) in
def hom (w : ι → ℕ) : Submodule K A := (restrictSupport K {a : WittMultiIndex dep | reversedSlotDegree p a =
    w}).map (gen dep K ν).toLinearMap

omit [Fact p.Prime] [Fintype ι] in
theorem gen_monomial_mem_hom (a : WittMultiIndex dep) : gen dep K ν (monomial a 1) ∈ hom p dep K ν (reversedSlotDegree p a) :=
  ⟨monomial a 1, (monomial_mem_restrictSupport K).2 (Or.inl rfl), rfl⟩

omit [Fact p.Prime] [Fintype ι] in
theorem one_mem_hom_zero : (1 : A) ∈ hom p dep K ν 0 := by
  have := gen_monomial_mem_hom (p := p) (K := K) (ν := ν) (0 : WittMultiIndex dep)
  rwa [reversedSlotDegree_zero, monomial_zero', map_one, map_one] at this

omit [Fact p.Prime] [Fintype ι] in
theorem mul_mem_hom_add {w w' : ι → ℕ} {x y : A} (hx : x ∈ hom p dep K ν w) (hy : y ∈ hom p dep K ν w') :
    x * y ∈ hom p dep K ν (w + w') := by
  obtain ⟨Q, hQ, rfl⟩ := hx
  obtain ⟨R, hR, rfl⟩ := hy
  refine ⟨Q * R, fun a ha => ?_, map_mul (gen dep K ν) Q R⟩
  obtain ⟨b, hb, b', hb', rfl⟩ := exists_add_of_mem_mul_support ha
  rw [Set.mem_ofPred_eq, reversedSlotDegree_add, show reversedSlotDegree p b = w from hQ hb,
      show reversedSlotDegree p b' = w' from hR hb']

omit [Fact p.Prime] [Fintype ι] in
theorem pow_mem_hom_single (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i s : ℕ) :
    ν l i ^ s ∈ hom p dep K ν (Pi.single l (p ^ i * s)) := by
  by_cases hi : i < dep l
  · have key : ∀ v : CoordIndex dep, ν v.1.1 v.1.2 ^ s ∈ hom p dep K ν (Pi.single v.1.1 (p ^ v.1.2 * s)) := fun v => by
      have := gen_monomial_mem_hom (p := p) (K := K) (ν := ν) (Finsupp.single (reverseCoord v) s)
      rwa [reversedSlotDegree_single, ← X_pow_eq_monomial, map_pow, gen_X, reverse_reverse2] at this
    exact key ⟨(l, i), hi⟩
  · rcases Nat.eq_zero_or_pos s with rfl | hs
    · simpa using one_mem_hom_zero
    · rw [hν l i (not_lt.1 hi), zero_pow hs.ne']
      exact Submodule.zero_mem _

variable (p K ν) in
def weightedCoeffBound (P : CoordPolynomial A dep) : Prop := ∀ I, P.coeff I ∈ hom p dep K ν (slotDegree p I)

omit [Fact p.Prime] [Fintype ι] in
theorem weightedCoeffBound_one : weightedCoeffBound p K ν (1 : CoordPolynomial A dep) := by
  intro I
  rw [coeff_one]
  split_ifs with h
  · rw [← h, slot_degree_zero]
    exact one_mem_hom_zero
  · exact Submodule.zero_mem _

omit [Fact p.Prime] [Fintype ι] in
theorem weightedCoeffBound.mul {P R : CoordPolynomial A dep} (hP : weightedCoeffBound p K ν P) (hR :
    weightedCoeffBound p K ν R) : weightedCoeffBound p K ν (P * R) := by
  intro I
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, slot_degree_add]
  exact mul_mem_hom_add (hP _) (hR _)

theorem weightedCoeffBound_selector (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i : ℕ) :
    weightedCoeffBound p K ν (branchSelector p dep c l i (ν l i)) := by
  intro I
  by_cases hI : (branchSelector p dep c l i (ν l i)).coeff I = 0
  · rw [hI]
    exact Submodule.zero_mem _
  · obtain ⟨s, z, hs, hz⟩ := branch_selector_coeff_form c hp l i _ I hI
    rw [hs, hz, ← nsmul_eq_mul]
    exact nsmul_mem (pow_mem_hom_single hν l i s) z

theorem weightedCoeffBound_prod_branchSelector (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (M : ℕ) :
    weightedCoeffBound p K ν (∏ l, ∏ i ∈ Finset.range M, branchSelector p dep c l i (ν l i)) :=
  Finset.prod_induction _ _ (fun _ _ => weightedCoeffBound.mul) weightedCoeffBound_one fun l _ =>
    Finset.prod_induction _ _ (fun _ _ => weightedCoeffBound.mul) weightedCoeffBound_one fun i _ => weightedCoeffBound_selector hp hν l i

theorem truncExp_apply_zero (hc : c 0 = 1) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) : wittCharacterSeries c n ξ 0 = 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine Finset.prod_eq_one fun k _ => ?_
  rw [zero_pow (pow_pos hp k).ne', mul_zero, Finset.sum_eq_single 0]
  · simp [hc]
  · intro i _ hi
    rw [zero_pow hi, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (pow_pos hp n)) h

omit [Fact p.Prime] in
theorem wittCharacterSeries_congr_coeff {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S} (h : ∀ k < n, ξ.coeff k = η.coeff k)
    (x : S) : wittCharacterSeries c n ξ x = wittCharacterSeries c n η x :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

theorem frobenius_coeff_char_p {S : Type} [CommRing S] [CharP S p] (i : ℕ) (ξ : WittVector p S) (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ).coeff k = ξ.coeff k ^ p ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

omit [Fintype ι] [DecidableEq ι] in
theorem ev_integerPoint_selector [CharP A p] (z : ι → ℤ) (l : ι) (i : ℕ) (x : A) :
    ev A dep (integerWittPoint p A z) (branchSelector p dep c l i x) = wittCharacterSeries c (dep l) (integerWittPoint p A z l) x := by
  have hx : (ev A dep (integerWittPoint p A z) : CoordPolynomial A dep →+* A) (C x) = x := (ev A dep (integerWittPoint p A z)).commutes x
  refine (map_witt_character_series c _ (ev A dep (integerWittPoint p A z) : CoordPolynomial A dep →+* A) _ _).trans ?_
  rw [hx]
  refine wittCharacterSeries_congr_coeff (fun k hk => ?_) x
  have hz : (⇑(WittVector.frobenius (p := p) (R := A)))^[i] (integerWittPoint p A z l) = integerWittPoint p A z l :=
    Function.iterate_fixed (map_intCast _ _) i
  rw [WittVector.map_coeff, CoordinateFamily.iterateFrobenius2, frobenius_coeff_char_p, map_pow, ← hz, frobenius_coeff_char_p]
  congr 1
  rw [wittVariables, WittVector.coeff_mk, dite_eq_left hk]
  exact ev_X _ _

omit [DecidableEq ι] in
theorem prod_index_eq_prod_range {R : Type} [CommMonoid R] (g : ι → ℕ → R) (hg : ∀ l i, dep l ≤ i → g l i = 1) {M : ℕ}
    (hM : ∀ l, dep l ≤ M) : ∏ β : CoordIndex dep, g β.1.1 (reverseCoord β).1.2 = ∏ l, ∏ i ∈ Finset.range M, g l i := by
  classical
  have h1 : ∏ β : CoordIndex dep, g β.1.1 (reverseCoord β).1.2 = ∏ β : CoordIndex dep, g β.1.1 β.1.2 :=
    Fintype.prod_equiv (Function.Involutive.toPerm reverseCoord reverse_reverse2) _ _ fun _ => rfl
  rw [h1, ← Finset.prod_product', ← Finset.prod_image (s := Finset.univ) (g := fun β : CoordIndex dep => β.1)
    (f := fun v : ι × ℕ => g v.1 v.2) fun _ _ _ _ h => Subtype.ext h]
  refine Finset.prod_subset (fun v hWitness => ?_) fun v _ hWitness => hg _ _ (not_lt.1 fun h => hWitness ?_)
  · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hWitness
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (β.2.trans_le (hM _))⟩
  · exact Finset.mem_image.2 ⟨⟨v, h⟩, Finset.mem_univ _, rfl⟩

omit [DecidableEq ι] in
theorem gen_productPoly_eq_ev [CharP K p] (hc : c 0 = 1) (hν : ∀ l i, dep l ≤ i → ν l i = 0) {M : ℕ} (hM : ∀ l, dep l ≤ M)
    (z : ι → ℤ) : gen dep K ν (integerCharacterPolynomial p dep c K z) =
      ev A dep (integerWittPoint p A z) (∏ l, ∏ i ∈ Finset.range M, branchSelector p dep c l i (ν l i)) := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  simp only [map_prod, ev_integerPoint_selector]
  rw [← prod_index_eq_prod_range (fun l i => wittCharacterSeries c (dep l) (integerWittPoint p A z l) (ν l i))
      (fun l i hi => by rw [hν l i hi, truncExp_apply_zero hc]) hM,
    integerCharacterPolynomial, map_prod]
  refine Finset.prod_congr rfl fun β _ => (map_witt_character_series c _ (gen dep K ν : CoordPolynomial K dep →+* A) _ _).trans ?_
  rw [RingHom.coe_coe, gen_X, ← CoordinateFamily.map_integer_family (gen dep K ν : CoordPolynomial K dep →+* A)]
  rfl

omit [DecidableEq ι] in
theorem constantCoeff_productPoly (hc : c 0 = 1) (z : ι → ℤ) : constantCoeff (integerCharacterPolynomial p dep c K z) = 1 := by
  rw [integerCharacterPolynomial, map_prod]
  exact Finset.prod_eq_one fun β _ => by rw [map_witt_character_series, constantCoeff_X, truncExp_apply_zero hc]

end AuxiliaryTheory.CoordinateModels.WittPolynomials.TruncatedDuality
