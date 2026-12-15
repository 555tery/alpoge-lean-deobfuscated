/- Reading edition
Uses weighted homogeneity to isolate the leading coefficient contribution in Witt
multiplication and derives transfer estimates between weighted coefficient ideals.
-/

module
public import P.Roth.B.BinaryWittAuxiliaryConstructionCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.Roth2.WittProductIdeals
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section PrimeParameters2
variable (p : ℕ) [Fact p.Prime]

def factorWeight (b : Fin 2) : Fin 2 × ℕ → ℕ := fun x => if x.1 = b then p ^ x.2 else 0

theorem isWeightedHomogeneous_wittSummand2 {σ : Type} (w : σ → ℕ) (f : MvPolynomial σ ℤ) (e i m : ℕ) (hi : i ≤ m)
    (hf : IsWeightedHomogeneous w f (e * p ^ i)) :
    IsWeightedHomogeneous w (C ((p : ℤ) ^ i) * f ^ p ^ (m - i)) (e * p ^ m) := by
  have h := (isWeightedHomogeneous_C w ((p : ℤ) ^ i)).mul (hf.pow (p ^ (m - i)))
  convert h using 1
  rw [smul_eq_mul, zero_add, ← mul_assoc, mul_comm (p ^ (m - i)) e, mul_assoc, ← pow_add, Nat.sub_add_cancel hi]

theorem witt_poly_weighted_homogeneous {σ : Type} (w : σ → ℕ) (f : ℕ → MvPolynomial σ ℤ) (e m : ℕ)
    (hf : ∀ i ≤ m, IsWeightedHomogeneous w (f i) (e * p ^ i)) :
    IsWeightedHomogeneous w (∑ i ∈ Finset.range (m + 1), C ((p : ℤ) ^ i) * f i ^ p ^ (m - i)) (e * p ^ m) := by
  apply IsWeightedHomogeneous.sum
  intro i hi
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact isWeightedHomogeneous_wittSummand2 p w (f i) e i m hi' (hf i hi')

theorem wittPolynomial_isWeightedHomogeneous (b c : Fin 2) (m : ℕ) :
    IsWeightedHomogeneous (factorWeight p b) (rename (Prod.mk c) (wittPolynomial p ℤ m))
      ((if c = b then 1 else 0) * p ^ m) := by
  have h := witt_poly_weighted_homogeneous p (factorWeight p b) (fun i => X (c, i)) (if c = b then 1 else 0) m
    (fun i _ => by
      convert isWeightedHomogeneous_X ℤ (factorWeight p b) (c, i) using 1
      simp only [factorWeight]
      split_ifs <;> simp)
  convert h using 1
  simp [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_mul, map_pow]

theorem isWeightedHomogeneous_wittMul (b : Fin 2) (m : ℕ) :
    IsWeightedHomogeneous (factorWeight p b) (WittVector.wittMul p m) (p ^ m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  have hWittMulStructure := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) m
  conv at hWittMulStructure => lhs; rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, Finset.sum_range_succ]
  simp only [map_mul, bind₁_C_right, bind₁_X_right, map_pow, Nat.sub_self, pow_zero, pow_one] at hWittMulStructure
  have hA := wittPolynomial_isWeightedHomogeneous p b 0 m
  have hB := wittPolynomial_isWeightedHomogeneous p b 1 m
  have hAB : IsWeightedHomogeneous (factorWeight p b)
      (rename (Prod.mk 0) (wittPolynomial p ℤ m) * rename (Prod.mk 1) (wittPolynomial p ℤ m)) (p ^ m) := by
    convert hA.mul hB using 1
    fin_cases b <;> simp
  have hS : IsWeightedHomogeneous (factorWeight p b)
      (∑ i ∈ Finset.range m, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (m - i)) (p ^ m) := by
    apply IsWeightedHomogeneous.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have := isWeightedHomogeneous_wittSummand2 p (factorWeight p b) (WittVector.wittMul p i) 1 i m hi'.le
      (by rw [one_mul]; exact ih i hi')
    rwa [one_mul] at this
  have hT : IsWeightedHomogeneous (factorWeight p b) (C ((p : ℤ) ^ m) * WittVector.wittMul p m) (p ^ m) := by
    have heq : C ((p : ℤ) ^ m) * WittVector.wittMul p m =
        rename (Prod.mk 0) (wittPolynomial p ℤ m) * rename (Prod.mk 1) (wittPolynomial p ℤ m) -
          ∑ i ∈ Finset.range m, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (m - i) := by
      rw [← hWittMulStructure]
      simp [WittVector.wittMul]
    rw [heq, ← mem_weightedHomogeneousSubmodule] at *
    exact Submodule.sub_mem _ hAB hS
  intro a ha
  apply hT
  rw [coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) ha

theorem wittMul_weight_eq {j : ℕ} {a : Fin 2 × ℕ →₀ ℕ} (ha : a ∈ (WittVector.wittMul p j).support) :
    ∑ x ∈ a.support, a x * factorWeight p 0 x = p ^ j := by
  have h := isWeightedHomogeneous_wittMul p 0 j (mem_support_iff.mp ha)
  rw [Finsupp.weight_apply, Finsupp.sum] at h
  simpa only [smul_eq_mul] using h

theorem wittMul_index_le {j : ℕ} {a : Fin 2 × ℕ →₀ ℕ} (ha : a ∈ (WittVector.wittMul p j).support) {i : ℕ}
    (hi : a (0, i) ≠ 0) : a (0, i) * p ^ i ≤ p ^ j := by
  rw [← wittMul_weight_eq p ha]
  have hmem : ((0 : Fin 2), i) ∈ a.support := Finsupp.mem_support_iff.mpr hi
  have := Finset.single_le_sum (f := fun x => a x * factorWeight p 0 x) (fun _ _ => Nat.zero_le _) hmem
  simpa [factorWeight] using this

theorem le_of_prime_pow_le_pow2 {i j : ℕ} (h : p ^ i ≤ p ^ j) : i ≤ j := by
  by_contra hij
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h1 : p ^ (j + 1) ≤ p ^ i := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 0 < p ^ j := pow_pos (by omega) j
  have h5 : p ^ j < p ^ (j + 1) := by rw [pow_succ]; nlinarith
  omega

end PrimeParameters2

section Product
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

def wittMulSupportFiltered (p : ℕ) [Fact p.Prime] (j : ℕ) : Finset (Fin 2 × ℕ →₀ ℕ) :=
  (WittVector.wittMul p j).support.filter fun a => a (0, j) = 0

def evalWittMulMonomial (l U : WittVector p S) (a : Fin 2 × ℕ →₀ ℕ) (c : ℤ) : S :=
  aeval (Function.uncurry ![l.coeff, U.coeff]) (monomial a c)

theorem wittMul_support_weight {j : ℕ} {a : Fin 2 × ℕ →₀ ℕ} (ha : a ∈ (WittVector.wittMul p j).support)
    (hj : a (0, j) ≠ 0) (c : ℤ) (l l' U : WittVector p S) :
    evalWittMulMonomial l U a c = l.coeff j * evalWittMulMonomial l' U (a - Finsupp.single (0, j) 1) c := by
  have hp := (Fact.out : p.Prime).two_le
  have hpj : 0 < p ^ j := pow_pos (by omega) j
  have hle := wittMul_index_le p ha hj
  have h1 : a (0, j) = 1 := by
    have : a (0, j) * p ^ j ≤ 1 * p ^ j := by rw [one_mul]; exact hle
    have := Nat.le_of_mul_le_mul_right this hpj
    omega
  have h0 : ∀ i, i ≠ j → a (0, i) = 0 := by
    intro i hij
    by_contra hi
    have hsub : ({((0 : Fin 2), j), (0, i)} : Finset (Fin 2 × ℕ)) ⊆ a.support := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finsupp.mem_support_iff.mpr hj
      · exact Finsupp.mem_support_iff.mpr hi
    have hPairNe : ((0 : Fin 2), j) ≠ (0, i) := fun h => hij (congrArg Prod.snd h).symm
    have := Finset.sum_le_sum_of_subset (f := fun x => a x * factorWeight p 0 x) hsub
    rw [Finset.sum_pair hPairNe, wittMul_weight_eq p ha] at this
    simp only [factorWeight, if_true, h1, one_mul] at this
    have : 1 ≤ a (0, i) * p ^ i := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hi (pow_pos (by omega) i).ne')
    omega
  have hsplit : a = Finsupp.single (0, j) 1 + (a - Finsupp.single (0, j) 1) := by
    ext x
    rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · omega
  have hMon : monomial a c = X ((0 : Fin 2), j) * monomial (a - Finsupp.single (0, j) 1) c := by
    rw [X, monomial_mul, one_mul, ← hsplit]
  rw [evalWittMulMonomial, evalWittMulMonomial, hMon, map_mul, aeval_X, aeval_monomial, aeval_monomial]
  congr 1
  refine congrArg _ (Finsupp.prod_congr fun x hx => ?_)
  obtain ⟨b, i⟩ := x
  have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  rcases hb with rfl | rfl
  · exfalso
    rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_apply] at hx
    by_cases hij : i = j
    · subst hij; simp [h1] at hx
    · rw [h0 i hij] at hx; simp at hx
  · rfl

theorem witt_mul_support_weight_bound {j : ℕ} {a : Fin 2 × ℕ →₀ ℕ} (ha : a ∈ (WittVector.wittMul p j).support)
    (hj : a (0, j) = 0) (c : ℤ) (l U : WittVector p S) (hl : ∀ i < j, l.coeff i = 0) : evalWittMulMonomial l U a c = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ a.support, x.1 = 0 := by
    by_contra h
    push_neg at h
    have hw := wittMul_weight_eq p ha
    rw [Finset.sum_eq_zero (fun x hx => by simp [factorWeight, h x hx])] at hw
    exact (pow_pos (by omega : 0 < p) j).ne' hw.symm
  obtain ⟨b, i⟩ := x
  simp only at hx0
  subst hx0
  have hai : a (0, i) ≠ 0 := Finsupp.mem_support_iff.mp hx
  have hpi : p ^ i ≤ a (0, i) * p ^ i := by
    simpa using Nat.mul_le_mul_right (p ^ i) (Nat.one_le_iff_ne_zero.mpr hai)
  have hij : i ≤ j := le_of_prime_pow_le_pow2 p (le_trans hpi (wittMul_index_le p ha hai))
  have hij' : i < j := lt_of_le_of_ne hij (fun h => hai (h ▸ hj))
  rw [evalWittMulMonomial, aeval_monomial, Finsupp.prod, Finset.prod_eq_zero hx, mul_zero]
  show l.coeff i ^ a (0, i) = 0
  rw [hl i hij', zero_pow hai]

theorem coeff_iterate_verschiebung_one (j i : ℕ) :
    ((⇑(WittVector.verschiebung : WittVector p S →+ WittVector p S))^[j] 1).coeff i = if i = j then 1 else 0 := by
  induction j generalizing i with
  | zero =>
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · have h1 := WittVector.one_coeff_eq_of_pos (p := p) (R := S) i hi
      simp [h1, hi.ne']
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases i with _ | i
    · simp [WittVector.verschiebung_coeff_zero]
    · rw [WittVector.verschiebung_coeff_succ, ih]
      simp

theorem coeff_verschiebung_one_mul [CharP S p] (j : ℕ) (U : WittVector p S) :
    ((⇑(WittVector.verschiebung : WittVector p S →+ WittVector p S))^[j] 1 * U).coeff j = U.coeff 0 ^ p ^ j := by
  induction j generalizing U with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← WittVector.verschiebung_mul_frobenius, WittVector.verschiebung_coeff_succ,
      ih, WittVector.coeff_frobenius_charP, ← pow_mul, ← pow_succ']

theorem wittMul_coeff_eq [CharP S p] (l U : WittVector p S) (j : ℕ) :
    (l * U).coeff j = l.coeff j * U.coeff 0 ^ p ^ j +
      ∑ a ∈ wittMulSupportFiltered p j, evalWittMulMonomial l U a ((WittVector.wittMul p j).coeff a) := by
  classical
  set c : S := ∑ a ∈ (WittVector.wittMul p j).support.filter (fun a => ¬ a (0, j) = 0),
    evalWittMulMonomial 0 U (a - Finsupp.single (0, j) 1) ((WittVector.wittMul p j).coeff a) with hc
  have key : ∀ l' : WittVector p S, (l' * U).coeff j = l'.coeff j * c +
      ∑ a ∈ wittMulSupportFiltered p j, evalWittMulMonomial l' U a ((WittVector.wittMul p j).coeff a) := by
    intro l'
    rw [WittVector.mul_coeff, WittVector.peval]
    conv_lhs => rw [MvPolynomial.as_sum (WittVector.wittMul p j), map_sum,
      ← Finset.sum_filter_add_sum_filter_not _ (fun a => a (0, j) = 0)]
    rw [add_comm, hc, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a ha => ?_) rfl
    rw [Finset.mem_filter] at ha
    exact wittMul_support_weight ha.1 ha.2 _ l' 0 U
  have h0 : ∑ a ∈ wittMulSupportFiltered p j, evalWittMulMonomial ((⇑(WittVector.verschiebung : WittVector p S →+ WittVector p S))^[j] 1)
      U a ((WittVector.wittMul p j).coeff a) = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [wittMulSupportFiltered, Finset.mem_filter] at ha
    exact witt_mul_support_weight_bound ha.1 ha.2 _ _ U
      (fun i hi => by rw [coeff_iterate_verschiebung_one, if_neg hi.ne])
  have hV := key ((⇑(WittVector.verschiebung : WittVector p S →+ WittVector p S))^[j] 1)
  rw [h0, add_zero, coeff_verschiebung_one_mul, coeff_iterate_verschiebung_one, if_pos rfl, one_mul] at hV
  rw [key l, ← hV]

end Product

section Ideal
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {n : ℕ}

def wittWeight (p n : ℕ) (a : WittMultiIndex (fun _ : Unit => n)) : ℕ :=
  Finsupp.weight (fun v : CoordIndex (fun _ : Unit => n) => p ^ v.1.2) a

def coeffMonomial (n : ℕ) (f : WittVector p S) (a : WittMultiIndex (fun _ : Unit => n)) : S := a.prod fun v e => f.coeff v.1.2 ^ e

def weightIdeal3 (n : ℕ) (f : WittVector p S) (w : ℕ) : Ideal S :=
  Submodule.span S {r | ∃ a, w ≤ wittWeight p n a ∧ r = coeffMonomial n f a}

theorem tupleExpWeight_add (a b : WittMultiIndex (fun _ : Unit => n)) :
    wittWeight p n (a + b) = wittWeight p n a + wittWeight p n b := by
  unfold wittWeight; exact map_add _ a b

theorem witt_weight_single (v : CoordIndex (fun _ : Unit => n)) (e : ℕ) :
    wittWeight p n (Finsupp.single v e) = e * p ^ v.1.2 := by
  unfold wittWeight
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), smul_eq_mul]

theorem coeffMonomial_add (f : WittVector p S) (a b : WittMultiIndex (fun _ : Unit => n)) :
    coeffMonomial n f (a + b) = coeffMonomial n f a * coeffMonomial n f b :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem coeffMonomial_zero (f : WittVector p S) : coeffMonomial n f 0 = 1 := Finsupp.prod_zero_index

theorem coeffMonomial_single (f : WittVector p S) (v : CoordIndex (fun _ : Unit => n)) (e : ℕ) :
    coeffMonomial n f (Finsupp.single v e) = f.coeff v.1.2 ^ e :=
  Finsupp.prod_single_index (pow_zero _)

theorem mem_weight_ideal_zero (f : WittVector p S) (x : S) : x ∈ weightIdeal3 (p := p) n f 0 := by
  have h1 : (1 : S) ∈ weightIdeal3 (p := p) n f 0 := Submodule.subset_span ⟨0, Nat.zero_le _, (coeffMonomial_zero f).symm⟩
  simpa using Ideal.mul_mem_left _ x h1

theorem weightedCoeffIdeal_antitone (f : WittVector p S) {w w' : ℕ} (h : w ≤ w') :
    weightIdeal3 (p := p) n f w' ≤ weightIdeal3 n f w :=
  Submodule.span_mono fun _ ⟨a, ha, hr⟩ => ⟨a, le_trans h ha, hr⟩

theorem coeff_pow_mem_weightedCoeffIdeal (f : WittVector p S) {j : ℕ} (hj : j < n) (e : ℕ) :
    f.coeff j ^ e ∈ weightIdeal3 (p := p) n f (e * p ^ j) :=
  Submodule.subset_span ⟨Finsupp.single ⟨((), j), hj⟩ e, (witt_weight_single (p := p) ⟨((), j), hj⟩ e).ge,
    (coeffMonomial_single f ⟨((), j), hj⟩ e).symm⟩

theorem mul_mem_weightedCoeffIdeal_add (f : WittVector p S) {w w' : ℕ} {x y : S} (hx : x ∈ weightIdeal3 (p := p) n f w)
    (hy : y ∈ weightIdeal3 (p := p) n f w') : x * y ∈ weightIdeal3 (p := p) n f (w + w') := by
  refine Submodule.span_induction (p := fun x _ => x * y ∈ weightIdeal3 (p := p) n f (w + w')) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, ha, rfl⟩
    refine Submodule.span_induction (p := fun y _ => coeffMonomial n f a * y ∈ weightIdeal3 (p := p) n f (w + w'))
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨b, hb, rfl⟩
      exact Submodule.subset_span ⟨a + b, by rw [tupleExpWeight_add]; omega, (coeffMonomial_add f a b).symm⟩
    · simp
    · intro y z _ _ h1 h2; rw [mul_add]; exact add_mem h1 h2
    · intro r y _ h; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r h
  · simp
  · intro x z _ _ h1 h2; rw [add_mul]; exact add_mem h1 h2
  · intro r x _ h; rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r h

theorem pow_mem_weight_ideal (f : WittVector p S) {w : ℕ} {x : S} (hx : x ∈ weightIdeal3 (p := p) n f w) (k : ℕ) :
    x ^ k ∈ weightIdeal3 (p := p) n f (k * w) := by
  induction k with
  | zero => rw [zero_mul]; exact mem_weight_ideal_zero f _
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact mul_mem_weightedCoeffIdeal_add f ih hx

theorem prod_mem_weightedCoeffIdeal {ι : Type} (f : WittVector p S) (s : Finset ι) (g : ι → S) (w : ι → ℕ)
    (h : ∀ i ∈ s, g i ∈ weightIdeal3 (p := p) n f (w i)) : ∏ i ∈ s, g i ∈ weightIdeal3 (p := p) n f (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mem_weight_ideal_zero (p := p) (n := n) f 1
  | insert c s hc ih =>
    rw [Finset.prod_insert hc, Finset.sum_insert hc]
    exact mul_mem_weightedCoeffIdeal_add f (h c (Finset.mem_insert_self c s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem indexWeight_mul_pow_eq_tupleExpWeight (hn : 1 ≤ n) (a : WittMultiIndex (fun _ : Unit => n)) :
    indexWeight p (1 : Unit → ℝ) a * (p : ℝ) ^ (n - 1) = (wittWeight p n a : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold indexWeight wittWeight
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [coordWeight, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.add_sub_cancel]
  field_simp
  ring

theorem approximationIdeal_eq_weightedCoeffIdeal {ι : Type} {K : Type} [Field K] {dep : ι →
    ℕ} (hn : 1 ≤ n) (f : WittVector p (CoordPolynomial K dep))
    (t : ℕ) : weightIdeal2 p K dep n f t = weightIdeal3 n f (t * p ^ (n - 1)) := by
  classical
  have hpos : (0 : ℝ) < (p : ℝ) ^ (n - 1) :=
    pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have hdeg : ∀ a : WittMultiIndex (fun _ : Unit => n), (t : ℝ) ≤ indexWeight p 1 a ↔ t * p ^ (n - 1) ≤ wittWeight p n a := by
    intro a
    have h := indexWeight_mul_pow_eq_tupleExpWeight (p := p) hn a
    constructor
    · intro ht
      have := mul_le_mul_of_nonneg_right ht hpos.le
      rw [h] at this
      exact_mod_cast this
    · intro hw
      by_contra hlt
      push_neg at hlt
      have := mul_lt_mul_of_pos_right hlt hpos
      rw [h] at this
      have hw' : ((t * p ^ (n - 1) : ℕ) : ℝ) ≤ wittWeight p n a := by exact_mod_cast hw
      push_cast at hw'
      linarith
  have hRealization : ∀ a : WittMultiIndex (fun _ : Unit => n), ev K (fun _ : Unit => n) (fun _ =>
      f) (monomial a 1) = coeffMonomial n f a := by
    intro a
    rw [ev, aeval_monomial, map_one, one_mul]
    rfl
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    intro r hr
    obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.mp hr
    rw [AlgHom.toLinearMap_apply]
    have hP' : P ∈ Submodule.span K ((fun a => monomial a (1 : K)) '' {a | (t : ℝ) ≤ indexWeight p 1 a}) := by
      rw [← restrictSupport_eq_span]; exact hP
    refine Submodule.span_induction (p := fun P _ => ev K (fun _ : Unit => n) (fun _ => f) P ∈ weightIdeal3 n f
      (t * p ^ (n - 1))) ?_ ?_ ?_ ?_ hP'
    · rintro _ ⟨a, ha, rfl⟩
      rw [hRealization]
      exact Submodule.subset_span ⟨a, (hdeg a).mp ha, rfl⟩
    · simp
    · intro x y _ _ h1 h2; rw [map_add]; exact add_mem h1 h2
    · intro c x _ h; rw [map_smul]; exact Submodule.smul_of_tower_mem _ c h
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    refine Ideal.subset_span (Submodule.mem_map.mpr ⟨monomial a 1, ?_, ?_⟩)
    · show monomial a 1 ∈ restrictSupport K {a | (t : ℝ) ≤ indexWeight p 1 a}
      rw [restrictSupport_eq_span]
      exact Submodule.subset_span ⟨a, (hdeg a).mpr ha, rfl⟩
    · rw [AlgHom.toLinearMap_apply, hRealization]

end Ideal

section Transfer
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [CharP S p] {n : ℕ}

theorem coeff_zero_pow_mul_coeff_mem_product_ideal (l U : WittVector p S) {j : ℕ} (hj : j < n) :
    U.coeff 0 ^ ((j + 1) * p ^ j) * l.coeff j ∈ weightIdeal3 n (l * U) (p ^ j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have hF : (l * U).coeff j ∈ weightIdeal3 n (l * U) (p ^ j) := by
    simpa using coeff_pow_mem_weightedCoeffIdeal (l * U) hj 1
  have hWeightedCoeffBound : ∀ a ∈ wittMulSupportFiltered p j, U.coeff 0 ^ (j * p ^ j) *
      evalWittMulMonomial l U a ((WittVector.wittMul p j).coeff a) ∈ weightIdeal3 n (l * U) (p ^ j) := by
    intro a ha
    rw [wittMulSupportFiltered, Finset.mem_filter] at ha
    have hw := wittMul_weight_eq p ha.1
    have hu : U.coeff 0 ^ (j * p ^ j) = ∏ x ∈ a.support, (U.coeff 0 ^ (j * factorWeight p 0 x)) ^ a x := by
      rw [← hw, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [← pow_mul]
      congr 1
      ring
    rw [evalWittMulMonomial, aeval_monomial, Finsupp.prod, hu, mul_left_comm, ← Finset.prod_mul_distrib]
    refine Ideal.mul_mem_left _ _ ?_
    have hmem := prod_mem_weightedCoeffIdeal (n := n) (l * U) a.support
      (fun x => (U.coeff 0 ^ (j * factorWeight p 0 x)) ^ a x * Function.uncurry ![l.coeff, U.coeff] x ^ a x)
      (fun x => a x * factorWeight p 0 x) fun x hx => ?_
    · rwa [hw] at hmem
    rw [← mul_pow]
    refine pow_mem_weight_ideal _ ?_ (a x)
    obtain ⟨b, i⟩ := x
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases hb with rfl | rfl
    · have hai : a (0, i) ≠ 0 := Finsupp.mem_support_iff.mp hx
      have hpi : p ^ i ≤ a (0, i) * p ^ i := by
        simpa using Nat.mul_le_mul_right (p ^ i) (Nat.one_le_iff_ne_zero.mpr hai)
      have hij : i ≤ j := le_of_prime_pow_le_pow2 p (le_trans hpi (wittMul_index_le p ha.1 hai))
      have hij' : i < j := lt_of_le_of_ne hij (fun h => hai (h ▸ ha.2))
      have hTailBound : U.coeff 0 ^ (j * factorWeight p 0 (0, i)) * Function.uncurry ![l.coeff, U.coeff] (0, i) =
          U.coeff 0 ^ ((j - (i + 1)) * p ^ i) * (U.coeff 0 ^ ((i + 1) * p ^ i) * l.coeff i) := by
        rw [← mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel hij']
        simp [factorWeight]
      rw [hTailBound, show factorWeight p 0 (0, i) = p ^ i by simp [factorWeight]]
      exact Ideal.mul_mem_left _ _ (ih i hij' (lt_trans hij' hj))
    · exact mem_weight_ideal_zero _ _
  have heq : U.coeff 0 ^ ((j + 1) * p ^ j) * l.coeff j = U.coeff 0 ^ (j * p ^ j) * (l * U).coeff j -
      ∑ a ∈ wittMulSupportFiltered p j, U.coeff 0 ^ (j * p ^ j) * evalWittMulMonomial l U a ((WittVector.wittMul p j).coeff a) := by
    rw [wittMul_coeff_eq l U j, ← Finset.mul_sum, add_one_mul, pow_add]
    ring
  rw [heq]
  exact sub_mem (Ideal.mul_mem_left _ _ hF) (Ideal.sum_mem _ hWeightedCoeffBound)

theorem exists_subindex_tupleExpWeight_in_range (hn : 1 ≤ n) (w : ℕ) :
    ∀ k (a : WittMultiIndex (fun _ : Unit => n)), wittWeight p n a = k → w ≤ k →
      ∃ b ≤ a, w ≤ wittWeight p n b ∧ wittWeight p n b < w + p ^ (n - 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a hk hw
  by_cases hlt : k < w + p ^ (n - 1)
  · exact ⟨a, le_rfl, hk ▸ hw, hk ▸ hlt⟩
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hN : 0 < p ^ (n - 1) := pow_pos hp _
  have ha : a ≠ 0 := by
    rintro rfl
    have : wittWeight p n (0 : WittMultiIndex (fun _ : Unit => n)) = 0 := by unfold wittWeight; exact map_zero _
    omega
  obtain ⟨v, hVMemSupport⟩ := Finsupp.support_nonempty_iff.mpr ha
  have hle : Finsupp.single v 1 ≤ a := Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hVMemSupport))
  have hsplit : wittWeight p n a = wittWeight p n (a - Finsupp.single v 1) + p ^ v.1.2 := by
    conv_lhs => rw [← tsub_add_cancel_of_le hle]
    rw [tupleExpWeight_add, witt_weight_single, one_mul]
  have hv1 : p ^ v.1.2 ≤ p ^ (n - 1) := Nat.pow_le_pow_right hp (by have h := v.2; change v.1.2 < n at h; omega)
  have hPowPos : 0 < p ^ v.1.2 := pow_pos hp _
  obtain ⟨b, hb, hb1, hb2⟩ := ih _ (by omega) (a - Finsupp.single v 1) rfl (by omega)
  exact ⟨b, le_trans hb tsub_le_self, hb1, hb2⟩

theorem coeff_zero_pow_mul_mem_weight_ideal_mul (hn : 1 ≤ n) (l U : WittVector p S) (t : ℕ) {Q : S}
    (hQ : Q ∈ weightIdeal3 n l (t * p ^ (n - 1))) :
    U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1)) * Q ∈ weightIdeal3 n (l * U) (t * p ^ (n - 1)) := by
  have hScaledCoeffMem : ∀ i, i < n → U.coeff 0 ^ (n * p ^ i) * l.coeff i ∈ weightIdeal3 n (l * U) (p ^ i) := by
    intro i hi
    have h := coeff_zero_pow_mul_coeff_mem_product_ideal l U hi
    have : U.coeff 0 ^ (n * p ^ i) * l.coeff i =
        U.coeff 0 ^ ((n - (i + 1)) * p ^ i) * (U.coeff 0 ^ ((i + 1) * p ^ i) * l.coeff i) := by
      rw [← mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel (by omega : i + 1 ≤ n)]
    rw [this]
    exact Ideal.mul_mem_left _ _ h
  have hMon : ∀ b : WittMultiIndex (fun _ : Unit => n),
      U.coeff 0 ^ (n * wittWeight p n b) * coeffMonomial n l b ∈ weightIdeal3 n (l * U) (wittWeight p n b) := by
    intro b
    have hw : wittWeight p n b = ∑ v ∈ b.support, b v * p ^ v.1.2 := by
      unfold wittWeight
      rw [Finsupp.weight_apply, Finsupp.sum]
      simp only [smul_eq_mul]
    have hm := prod_mem_weightedCoeffIdeal (n := n) (l * U) b.support
      (fun v => (U.coeff 0 ^ (n * p ^ v.1.2) * l.coeff v.1.2) ^ b v) (fun v => b v * p ^ v.1.2)
      fun v _ => pow_mem_weight_ideal _ (hScaledCoeffMem v.1.2 v.2) (b v)
    rw [← hw] at hm
    convert hm using 1
    rw [coeffMonomial, Finsupp.prod, hw, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [mul_pow, ← pow_mul]
    congr 2
    ring
  refine Submodule.span_induction
    (p := fun x _ => U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1)) * x ∈ weightIdeal3 n (l * U) (t * p ^ (n - 1)))
    ?_ ?_ ?_ ?_ hQ
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hb1, hb2⟩ := exists_subindex_tupleExpWeight_in_range (p := p) hn _ _ a rfl ha
    have hab : coeffMonomial n l a = coeffMonomial n l b * coeffMonomial n l (a - b) := by
      rw [← coeffMonomial_add, add_tsub_cancel_of_le hb]
    have hTupleWeightLe : wittWeight p n b ≤ p ^ (n - 1) * (t + 1) := by
      have : p ^ (n - 1) * (t + 1) = t * p ^ (n - 1) + p ^ (n - 1) := by ring
      rw [this]; exact hb2.le
    have hNTupleWeightLe : n * wittWeight p n b ≤ n * p ^ (n - 1) * (t + 1) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left n hTupleWeightLe
    have : U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1)) * coeffMonomial n l a =
        (U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1) - n * wittWeight p n b) * coeffMonomial n l (a - b)) *
          (U.coeff 0 ^ (n * wittWeight p n b) * coeffMonomial n l b) := by
      rw [hab]
      calc _ = U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1) - n * wittWeight p n b + n * wittWeight p n b) *
            (coeffMonomial n l b * coeffMonomial n l (a - b)) := by rw [Nat.sub_add_cancel hNTupleWeightLe]
        _ = _ := by rw [pow_add]; ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (weightedCoeffIdeal_antitone _ hb1 (hMon b))
  · simp
  · intro x y _ _ h1 h2; rw [mul_add]; exact add_mem h1 h2
  · intro r x _ h; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r h

end Transfer

end ArithmeticCore.Roth2.WittProductIdeals
