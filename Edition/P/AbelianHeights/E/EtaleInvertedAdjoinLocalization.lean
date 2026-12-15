/- Reading edition
Studies subrings adjoining coordinates with an inverted integer and an inverted
polynomial, identifying them with localizations of quotients and transferring étaleness
and formal unramifiedness to rational adjoins.
-/

module
public import P.Arithmetic.E.EffectivePolynomialAlgebraFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization.EtaleLocalization
open MvPolynomial ArithmeticCore.Specialization12

def nonzeroIntegerImages (A : Type*) [CommRing A] : Submonoid A := (nonZeroDivisors ℤ).map (Int.castRingHom A)

theorem map_intNonZeroDivisors_eq {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    (nonzeroIntegerImages A).map f = nonzeroIntegerImages B := by
  ext x
  simp only [nonzeroIntegerImages, Submonoid.mem_map]
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨n, hn, by simp⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, ⟨n, hn, rfl⟩, by simp⟩

theorem isLocalization_intNonZeroDivisors_of {A T : Type*} [CommRing A] [CommRing T] [Algebra A T]
    (hinj : Function.Injective (algebraMap A T)) (hunit : ∀ n : ℤ, n ≠ 0 → IsUnit (n : T))
    (hsurj : ∀ x : T, ∃ (p : A) (n : ℤ), n ≠ 0 ∧ x * n = algebraMap A T p) :
    IsLocalization (nonzeroIntegerImages A) T := by
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, hn, rfl⟩
    simpa using hunit n (nonZeroDivisors.ne_zero hn)
  · intro x
    obtain ⟨p, n, hn, h⟩ := hsurj x
    exact ⟨(p, ⟨(n : A), n, mem_nonZeroDivisors_of_ne_zero hn, by simp⟩), by simpa using h⟩
  · intro x y h
    exact ⟨1, by simpa using hinj h⟩

theorem ring_hom_ext_of_eq_on_X {ι T : Type*} [CommRing T] {f f' : MvPolynomial ι ℤ →+* T}
    (h : ∀ i, f (X i) = f' (X i)) : f = f' :=
  MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n) h

theorem map_aeval_int {ι T T' : Type*} [CommRing T] [CommRing T'] (f : T →+* T') (x : ι → T)
    (p : MvPolynomial ι ℤ) : f (aeval x p) = aeval (fun i => f (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

section
variable {K σ ι : Type} [Field K]

theorem aeval_mem_subring5 {S : Type} [SetLike S K] [SubringClass S K] (T : S) {v : σ → K} (h : ∀ s, v s ∈ T)
    (p : MvPolynomial σ ℤ) : aeval v p ∈ T := by
  induction p using MvPolynomial.induction_on with
  | C n =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p s hp => rw [map_mul, aeval_X]; exact mul_mem hp (h s)

theorem exists_int_mul_eq_aeval_of_mem [CharZero K] (w : ι → K) {q : K} (hq : q ∈ rationalAdjoin w) :
    ∃ (p : MvPolynomial ι ℤ) (n : ℤ), n ≠ 0 ∧ q * n = aeval w p := by
  induction hq using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨X i, 1, one_ne_zero, by simp⟩
  | algebraMap r =>
    refine ⟨C r.num, r.den, by exact_mod_cast r.den_ne_zero, ?_⟩
    rw [aeval_C, algebraMap_int_eq, eq_intCast, eq_ratCast]
    push_cast
    rw [Rat.cast_def]
    field_simp
  | add x y _ _ hx hy =>
    obtain ⟨p, n, hn, h⟩ := hx
    obtain ⟨p', n', hn', h'⟩ := hy
    refine ⟨p * C n' + p' * C n, n * n', mul_ne_zero hn hn', ?_⟩
    simp only [map_add, map_mul, eq_intCast, map_intCast, ← h, ← h']
    push_cast
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨p, n, hn, h⟩ := hx
    obtain ⟨p', n', hn', h'⟩ := hy
    refine ⟨p * p', n * n', mul_ne_zero hn hn', ?_⟩
    rw [map_mul, ← h, ← h']
    push_cast
    ring

theorem int_inv_mem_adjoinWithInverse (w : ι → K) (a : ℤ) : (a : K)⁻¹ ∈ adjoinWithInverse a.natAbs w := by
  have h1 : ((a.natAbs : ℕ) : K)⁻¹ ∈ adjoinWithInverse a.natAbs w := Subring.subset_closure (Set.mem_insert _ _)
  rcases Int.natAbs_eq a with h | h
  · have : (a : K) = ((a.natAbs : ℕ) : K) := by rw [h]; simp
    rw [this]
    exact h1
  · have : (a : K) = -((a.natAbs : ℕ) : K) := by rw [h]; simp
    rw [this, inv_neg]
    exact neg_mem h1

theorem exists_pow_mul_eq_aeval_of_mem (w : ι → K) (a : ℤ) {r : K} (hr : r ∈ adjoinWithInverse a.natAbs w) :
    ∃ (p : MvPolynomial ι ℤ) (k : ℕ), r * (a : K) ^ k = aeval w p := by
  induction hr using Subring.closure_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨i, rfl⟩
    · refine ⟨C (a.natAbs : ℤ), 2, ?_⟩
      have hsq : (a : K) ^ 2 = ((a.natAbs : ℕ) : K) ^ 2 := by
        rw [← Int.cast_natCast, ← Int.cast_pow, ← Int.cast_pow, Int.natAbs_sq]
      rw [aeval_C, algebraMap_int_eq, eq_intCast, hsq, Int.cast_natCast]
      by_cases h0 : ((a.natAbs : ℕ) : K) = 0
      · simp [h0]
      · field_simp
    · exact ⟨X i, 0, by simp⟩
  | zero => exact ⟨0, 0, by simp⟩
  | one => exact ⟨1, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, k, h⟩ := hx
    obtain ⟨p', k', h'⟩ := hy
    refine ⟨p * C (a ^ k') + p' * C (a ^ k), k + k', ?_⟩
    simp only [map_add, map_mul, map_pow, eq_intCast, map_intCast, ← h, ← h']
    ring
  | neg x _ hx =>
    obtain ⟨p, k, h⟩ := hx
    exact ⟨-p, k, by rw [map_neg, ← h]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, k, h⟩ := hx
    obtain ⟨p', k', h'⟩ := hy
    refine ⟨p * p', k + k', ?_⟩
    rw [map_mul, ← h, ← h']
    ring

theorem adjoin_with_inverse_le_rational_adjoin [CharZero K] (w : ι → K) (n : ℕ) : adjoinWithInverse n w ≤ (rationalAdjoin w).toSubring := by
  refine Subring.closure_le.2 ?_
  rintro x (rfl | ⟨i, rfl⟩)
  · have : ((n : K))⁻¹ = algebraMap ℚ K ((n : ℚ)⁻¹) := by simp
    rw [this]
    exact (rationalAdjoin w).algebraMap_mem _
  · exact Algebra.subset_adjoin ⟨i, rfl⟩

end

section Reindexing
variable {K σ ι : Type} [Field K] (v : σ → K) (e : ι → σ)

abbrev extendByInverse (t : MvPolynomial σ ℤ) : Option σ → K := fun o => o.elim (aeval v t)⁻¹ v

abbrev invertedAdjoin (t : MvPolynomial σ ℤ) (n : ℕ) : Subalgebra (adjoinWithInverse n (v ∘ e)) K :=
  Algebra.adjoin (adjoinWithInverse n (v ∘ e)) (Set.range (extendByInverse v t))

variable (t : MvPolynomial σ ℤ)

theorem var_mem_invertedAdjoin (n : ℕ) (s : σ) : v s ∈ invertedAdjoin v e t n :=
  Algebra.subset_adjoin ⟨some s, rfl⟩

theorem aeval_mem_invertedAdjoin (n : ℕ) (p : MvPolynomial σ ℤ) : aeval v p ∈ invertedAdjoin v e t n :=
  aeval_mem_subring5 _ (var_mem_invertedAdjoin v e t n) p

theorem base_mem_invertedAdjoin (n : ℕ) {r : K} (hr : r ∈ adjoinWithInverse n (v ∘ e)) : r ∈ invertedAdjoin v e t n :=
  (invertedAdjoin v e t n).algebraMap_mem (⟨r, hr⟩ : adjoinWithInverse n (v ∘ e))

theorem exists_pow_mul_eq_aeval_invertedAdjoin (a : ℤ) (hu : aeval v t ≠ 0) {b : K} (hb : b ∈ invertedAdjoin v e t a.natAbs) :
    ∃ (p : MvPolynomial σ ℤ) (k : ℕ), b * ((a : K) * aeval v t) ^ k = aeval v p := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨o, rfl⟩ := hx
    cases o with
    | none =>
      refine ⟨C a, 1, ?_⟩
      simp only [extendByInverse, Option.elim_none, pow_one, eq_intCast, map_intCast]
      field_simp
    | some s => exact ⟨X s, 0, by simp⟩
  | algebraMap r =>
    obtain ⟨q, k, h⟩ := exists_pow_mul_eq_aeval_of_mem (v ∘ e) a r.2
    refine ⟨rename e q * t ^ k, k, ?_⟩
    change (r : K) * _ = _
    rw [map_mul, map_pow, aeval_rename, ← h, mul_pow]
    ring
  | add x y _ _ hx hy =>
    obtain ⟨p, k, h⟩ := hx
    obtain ⟨p', k', h'⟩ := hy
    refine ⟨p * (C a * t) ^ k' + p' * (C a * t) ^ k, k + k', ?_⟩
    simp only [map_add, map_mul, map_pow, eq_intCast, map_intCast, ← h, ← h']
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨p, k, h⟩ := hx
    obtain ⟨p', k', h'⟩ := hy
    refine ⟨p * p', k + k', ?_⟩
    rw [map_mul, ← h, ← h']
    ring

variable (I : Ideal (MvPolynomial σ ℤ)) (hI : ∀ p, p ∈ I ↔ aeval v p = 0)

def quotientEval3 : MvPolynomial σ ℤ ⧸ I →+* K :=
  Ideal.Quotient.lift I (aeval v).toRingHom fun p hp => (hI p).1 hp

theorem quotientEval_mk (p : MvPolynomial σ ℤ) : quotientEval3 v I hI (Ideal.Quotient.mk I p) = aeval v p := by
  simp [quotientEval3]

theorem quotientEval_injective : Function.Injective (quotientEval3 v I hI) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotientEval_mk] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.2 ((hI p).2 hx)

include hI in
theorem exists_localization_equiv_aeval [CharZero K] (a : ℤ) (ha : a ≠ 0) (hu : aeval v t ≠ 0) :
    ∃ φ : Localization.Away (Ideal.Quotient.mk I (C a * t)) ≃+* invertedAdjoin v e t a.natAbs,
      ∀ p, (φ (algebraMap _ _ (Ideal.Quotient.mk I p)) : K) = aeval v p := by
  have hmem : ∀ x, quotientEval3 v I hI x ∈ invertedAdjoin v e t a.natAbs := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [quotientEval_mk]
    exact aeval_mem_invertedAdjoin v e t _ p
  let ψ : MvPolynomial σ ℤ ⧸ I →+* invertedAdjoin v e t a.natAbs := (quotientEval3 v I hI).codRestrict _ hmem
  have hψ : ∀ p, (ψ (Ideal.Quotient.mk I p) : K) = aeval v p := fun p => quotientEval_mk v I hI p
  let _ : Algebra (MvPolynomial σ ℤ ⧸ I) (invertedAdjoin v e t a.natAbs) := ψ.toAlgebra
  have ha' : (a : K) ≠ 0 := Int.cast_ne_zero.2 ha
  have hloc : IsLocalization (Submonoid.powers (Ideal.Quotient.mk I (C a * t))) (invertedAdjoin v e t a.natAbs) := by
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      change IsUnit (ψ (_ ^ k))
      rw [map_pow]
      refine IsUnit.pow k (isUnit_iff_exists_inv.2 ⟨⟨(a : K)⁻¹ * (aeval v t)⁻¹, mul_mem
        (base_mem_invertedAdjoin v e t _ (int_inv_mem_adjoinWithInverse _ a)) (Algebra.subset_adjoin ⟨none, rfl⟩)⟩,
        Subtype.ext ?_⟩)
      simp only [Subalgebra.coe_mul, Subalgebra.coe_one, hψ, map_mul, eq_intCast, map_intCast]
      push_cast
      field_simp
    · intro x
      obtain ⟨p, k, h⟩ := exists_pow_mul_eq_aeval_invertedAdjoin v e t a hu x.2
      refine ⟨(Ideal.Quotient.mk I p, ⟨Ideal.Quotient.mk I (C a * t) ^ k, k, rfl⟩), Subtype.ext ?_⟩
      change (x : K) * (ψ (Ideal.Quotient.mk I (C a * t) ^ k) : K) = ψ (Ideal.Quotient.mk I p)
      rw [map_pow, Subalgebra.coe_pow, hψ, hψ, ← h]
      simp
    · intro x y h
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul]
      exact quotientEval_injective v I hI (congrArg Subtype.val h)
  refine ⟨(IsLocalization.algEquiv (Submonoid.powers (Ideal.Quotient.mk I (C a * t)))
    (Localization.Away (Ideal.Quotient.mk I (C a * t))) (invertedAdjoin v e t a.natAbs)).toRingEquiv, fun p => ?_⟩
  rw [AlgEquiv.coe_ringEquiv, AlgEquiv.commutes]
  exact hψ p

def polyToInvertedAdjoin (n : ℕ) : MvPolynomial ι ℤ →+* invertedAdjoin v e t n :=
  (aeval fun i => (⟨v (e i), var_mem_invertedAdjoin v e t n (e i)⟩ : invertedAdjoin v e t n)).toRingHom

theorem polyToInvertedAdjoin_apply (n : ℕ) (p : MvPolynomial ι ℤ) : (polyToInvertedAdjoin v e t n p : K) = aeval (v ∘ e) p :=
  map_aeval_int (invertedAdjoin v e t n).val.toRingHom _ p

include hI in
theorem etale_localized_aeval_iff [CharZero K] (a : ℤ) (ha : a ≠ 0) (hu : aeval v t ≠ 0) :
    (aeval fun i => algebraMap (MvPolynomial σ ℤ ⧸ I) (Localization.Away (Ideal.Quotient.mk I (C a * t)))
      (Ideal.Quotient.mk I (X (e i))) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom.Etale ↔
      (polyToInvertedAdjoin v e t a.natAbs).Etale := by
  obtain ⟨φ, hφ⟩ := exists_localization_equiv_aeval v e t I hI a ha hu
  set Φ := (aeval fun i => algebraMap (MvPolynomial σ ℤ ⧸ I) (Localization.Away (Ideal.Quotient.mk I (C a * t)))
      (Ideal.Quotient.mk I (X (e i))) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom with hΦ
  have h : φ.toRingHom.comp Φ = polyToInvertedAdjoin v e t a.natAbs := by
    refine ring_hom_ext_of_eq_on_X fun i => Subtype.ext ?_
    rw [polyToInvertedAdjoin_apply]
    simp [Φ, hφ]
  constructor
  · intro hE
    rw [← h]
    exact RingHom.Etale.respectsIso.1 Φ φ hE
  · intro hE
    have h' : Φ = φ.symm.toRingHom.comp (φ.toRingHom.comp Φ) := RingHom.ext fun x => by simp
    rw [h', h]
    exact RingHom.Etale.respectsIso.1 _ φ.symm hE

theorem aeval_injective_of_etale (n : ℕ) (hE : (polyToInvertedAdjoin v e t n).Etale) :
    Function.Injective (aeval (v ∘ e) : MvPolynomial ι ℤ →ₐ[ℤ] K) := by
  let _ : Algebra (MvPolynomial ι ℤ) (invertedAdjoin v e t n) := (polyToInvertedAdjoin v e t n).toAlgebra
  have : Algebra.Etale (MvPolynomial ι ℤ) (invertedAdjoin v e t n) := RingHom.etale_algebraMap.1 hE
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hNonzero
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := invertedAdjoin v e t n)
    (mem_nonZeroDivisors_of_ne_zero hNonzero)
  have h1 : p • (1 : invertedAdjoin v e t n) = p • (0 : invertedAdjoin v e t n) := by
    rw [smul_zero, Algebra.smul_def, mul_one]
    apply Subtype.ext
    change (polyToInvertedAdjoin v e t n p : K) = 0
    rw [polyToInvertedAdjoin_apply]
    exact hp
  exact one_ne_zero (hreg h1)

def polyToAdjoinWithInverse (n : ℕ) : MvPolynomial ι ℤ →+* adjoinWithInverse n (v ∘ e) :=
  (aeval fun i => (⟨v (e i), Subring.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩ :
    adjoinWithInverse n (v ∘ e))).toRingHom

theorem polyToAdjoinWithInverse_apply (n : ℕ) (p : MvPolynomial ι ℤ) : (polyToAdjoinWithInverse v e n p : K) = aeval (v ∘ e) p :=
  map_aeval_int (adjoinWithInverse n (v ∘ e)).subtype _ p

theorem polyToAdjoinWithInverse_etale [CharZero K] (a : ℤ) (ha : a ≠ 0)
    (hinj : Function.Injective (aeval (v ∘ e) : MvPolynomial ι ℤ →ₐ[ℤ] K)) :
    (polyToAdjoinWithInverse v e a.natAbs).Etale := by
  let _ : Algebra (MvPolynomial ι ℤ) (adjoinWithInverse a.natAbs (v ∘ e)) := (polyToAdjoinWithInverse v e a.natAbs).toAlgebra
  have ha' : (a : K) ≠ 0 := Int.cast_ne_zero.2 ha
  have : IsLocalization.Away (C a : MvPolynomial ι ℤ) (adjoinWithInverse a.natAbs (v ∘ e)) := by
    rw [IsLocalization.Away, isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      change IsUnit (polyToAdjoinWithInverse v e a.natAbs (_ ^ k))
      rw [map_pow]
      refine IsUnit.pow k (isUnit_iff_exists_inv.2 ⟨⟨(a : K)⁻¹, int_inv_mem_adjoinWithInverse _ a⟩, Subtype.ext ?_⟩)
      change (polyToAdjoinWithInverse v e a.natAbs (C a) : K) * (a : K)⁻¹ = 1
      rw [polyToAdjoinWithInverse_apply, aeval_C, algebraMap_int_eq, eq_intCast]
      field_simp
    · intro x
      obtain ⟨p, k, h⟩ := exists_pow_mul_eq_aeval_of_mem (v ∘ e) a x.2
      refine ⟨(p, ⟨C a ^ k, k, rfl⟩), Subtype.ext ?_⟩
      change (x : K) * (polyToAdjoinWithInverse v e a.natAbs (C a ^ k) : K) = polyToAdjoinWithInverse v e a.natAbs p
      rw [polyToAdjoinWithInverse_apply, polyToAdjoinWithInverse_apply, map_pow, aeval_C, algebraMap_int_eq, eq_intCast, h]
    · intro x y h
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul]
      apply hinj
      have h' := congrArg Subtype.val h
      change (polyToAdjoinWithInverse v e a.natAbs x : K) = polyToAdjoinWithInverse v e a.natAbs y at h'
      rwa [polyToAdjoinWithInverse_apply, polyToAdjoinWithInverse_apply] at h'
  exact RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway (C a))

end Reindexing

section Rational
variable {K σ ι : Type} [Field K] [CharZero K] (v : σ → K) (e : ι → σ) (t : MvPolynomial σ ℤ)

abbrev rationalInvertedAdjoin : Subalgebra (rationalAdjoin (v ∘ e)) K := Algebra.adjoin (rationalAdjoin (v ∘ e)) (Set.range (extendByInverse v t))

theorem mem_rationalInvertedAdjoin_of_mem (n : ℕ) {x : K} (hx : x ∈ invertedAdjoin v e t n) : x ∈ rationalInvertedAdjoin v e t := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r => exact (rationalInvertedAdjoin v e t).algebraMap_mem (⟨r, adjoin_with_inverse_le_rational_adjoin _ n r.2⟩ : rationalAdjoin (v ∘ e))
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem exists_int_mul_mem_invertedAdjoin (n : ℕ) {b : K} (hb : b ∈ rationalInvertedAdjoin v e t) :
    ∃ c ∈ invertedAdjoin v e t n, ∃ m : ℤ, m ≠ 0 ∧ b * m = c := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx => exact ⟨x, Algebra.subset_adjoin hx, 1, one_ne_zero, by simp⟩
  | algebraMap q =>
    obtain ⟨p, m, hm, h⟩ := exists_int_mul_eq_aeval_of_mem (v ∘ e) q.2
    exact ⟨aeval (v ∘ e) p, aeval_mem_subring5 _ (fun i => var_mem_invertedAdjoin v e t n (e i)) p, m, hm, h⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, m, hm, h⟩ := hx
    obtain ⟨c', hc', m', hm', h'⟩ := hy
    refine ⟨c * m' + c' * m, add_mem (mul_mem hc (intCast_mem _ _)) (mul_mem hc' (intCast_mem _ _)), m * m',
      mul_ne_zero hm hm', ?_⟩
    rw [← h, ← h']
    push_cast
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc, m, hm, h⟩ := hx
    obtain ⟨c', hc', m', hm', h'⟩ := hy
    refine ⟨c * c', mul_mem hc hc', m * m', mul_ne_zero hm hm', ?_⟩
    rw [← h, ← h']
    push_cast
    ring

theorem is_unit_int_cast_of_inv_mem {S : Type} [SetLike S K] [SubringClass S K] (T : S) (h : ∀ n : ℤ, (n : K)⁻¹ ∈ T)
    (n : ℤ) (hn : n ≠ 0) : IsUnit (n : T) :=
  isUnit_iff_exists_inv.2 ⟨⟨(n : K)⁻¹, h n⟩, Subtype.ext (by
    push_cast
    exact mul_inv_cancel₀ (Int.cast_ne_zero.2 hn))⟩

theorem int_inv_mem_rationalAdjoin (n : ℤ) : (n : K)⁻¹ ∈ rationalAdjoin (v ∘ e) := by
  have : (n : K)⁻¹ = algebraMap ℚ K ((n : ℚ)⁻¹) := by simp
  rw [this]
  exact (rationalAdjoin (v ∘ e)).algebraMap_mem _

theorem int_inv_mem_rationalInvertedAdjoin (n : ℤ) : (n : K)⁻¹ ∈ rationalInvertedAdjoin v e t :=
  (rationalInvertedAdjoin v e t).algebraMap_mem (⟨_, int_inv_mem_rationalAdjoin v e n⟩ : rationalAdjoin (v ∘ e))

def polyToRationalAdjoin : MvPolynomial ι ℤ →+* rationalAdjoin (v ∘ e) :=
  (aeval fun i => (⟨v (e i), Algebra.subset_adjoin ⟨i, rfl⟩⟩ : rationalAdjoin (v ∘ e))).toRingHom

theorem polyToRationalAdjoin_apply (p : MvPolynomial ι ℤ) : (polyToRationalAdjoin v e p : K) = aeval (v ∘ e) p :=
  map_aeval_int (rationalAdjoin (v ∘ e)).val.toRingHom _ p

def invertedAdjoinInclusion (n : ℕ) : invertedAdjoin v e t n →+* rationalInvertedAdjoin v e t :=
  (invertedAdjoin v e t n).val.toRingHom.codRestrict (rationalInvertedAdjoin v e t) fun x => mem_rationalInvertedAdjoin_of_mem v e t n x.2

def adjoinWithInverseInclusion (n : ℕ) : adjoinWithInverse n (v ∘ e) →+* rationalAdjoin (v ∘ e) :=
  (adjoinWithInverse n (v ∘ e)).subtype.codRestrict (rationalAdjoin (v ∘ e)) fun x => adjoin_with_inverse_le_rational_adjoin _ n x.2

theorem invertedAdjoinInclusion_apply (n : ℕ) (x : invertedAdjoin v e t n) : (invertedAdjoinInclusion v e t n x : K) = x := by
  rw [invertedAdjoinInclusion, RingHom.codRestrict_apply]
  rfl

theorem adjoinWithInverseInclusion_apply (n : ℕ) (x : adjoinWithInverse n (v ∘ e)) : (adjoinWithInverseInclusion v e n x : K) = x := by
  rw [adjoinWithInverseInclusion, RingHom.codRestrict_apply]
  rfl

theorem algebraMap_rationalInvertedAdjoin_coe (q : rationalAdjoin (v ∘ e)) :
    ((algebraMap (rationalAdjoin (v ∘ e)) (rationalInvertedAdjoin v e t) q : rationalInvertedAdjoin v e t) : K) = q := by
  rw [Subalgebra.coe_algebraMap]
  rfl

omit [CharZero K] in
theorem algebraMap_invertedAdjoin_coe (n : ℕ) (r : adjoinWithInverse n (v ∘ e)) :
    ((algebraMap (adjoinWithInverse n (v ∘ e)) (invertedAdjoin v e t n) r : invertedAdjoin v e t n) : K) = r := by
  rw [Subalgebra.coe_algebraMap]
  rfl

@[instance_reducible] def polyAlgebraInvertedAdjoin (n : ℕ) : Algebra (MvPolynomial ι ℤ) (invertedAdjoin v e t n) :=
  (polyToInvertedAdjoin v e t n).toAlgebra
@[instance_reducible] def polyAlgebraRationalAdjoin : Algebra (MvPolynomial ι ℤ) (rationalAdjoin (v ∘ e)) := (polyToRationalAdjoin v e).toAlgebra
@[instance_reducible] def invertedAdjoinAlgebraRational (n : ℕ) : Algebra (invertedAdjoin v e t n) (rationalInvertedAdjoin v e t) :=
  (invertedAdjoinInclusion v e t n).toAlgebra
@[instance_reducible] def polyAlgebraRationalInvertedAdjoin : Algebra (MvPolynomial ι ℤ) (rationalInvertedAdjoin v e t) :=
  ((algebraMap (rationalAdjoin (v ∘ e)) (rationalInvertedAdjoin v e t)).comp (polyToRationalAdjoin v e)).toAlgebra

@[instance_reducible] def adjoinWithInverseAlgebraRational (n : ℕ) : Algebra (adjoinWithInverse n (v ∘ e)) (rationalAdjoin (v ∘ e)) :=
  (adjoinWithInverseInclusion v e n).toAlgebra
@[instance_reducible] def adjoinWithInverseAlgebraInverted (n : ℕ) : Algebra (adjoinWithInverse n (v ∘ e)) (rationalInvertedAdjoin v e t) :=
  ((algebraMap (rationalAdjoin (v ∘ e)) (rationalInvertedAdjoin v e t)).comp (adjoinWithInverseInclusion v e n)).toAlgebra

theorem algebraMap_adjoinWithInverse_rational (n : ℕ) (x : adjoinWithInverse n (v ∘ e)) :
    @algebraMap _ _ _ _ (adjoinWithInverseAlgebraRational v e n) x = adjoinWithInverseInclusion v e n x := rfl
theorem algebraMap_adjoinWithInverse_inverted (n : ℕ) (x : adjoinWithInverse n (v ∘ e)) :
    @algebraMap _ _ _ _ (adjoinWithInverseAlgebraInverted v e t n) x =
      algebraMap (rationalAdjoin (v ∘ e)) (rationalInvertedAdjoin v e t) (adjoinWithInverseInclusion v e n x) :=
  rfl
omit [CharZero K] in
theorem algebraMap_poly_invertedAdjoin (n : ℕ) (p : MvPolynomial ι ℤ) :
    @algebraMap _ _ _ _ (polyAlgebraInvertedAdjoin v e t n) p = polyToInvertedAdjoin v e t n p := rfl
theorem algebraMap_poly_rationalAdjoin (p : MvPolynomial ι ℤ) : @algebraMap _ _ _ _ (polyAlgebraRationalAdjoin v e) p = polyToRationalAdjoin v e p := rfl
theorem algebraMap_invertedAdjoin_rational (n : ℕ) (x : invertedAdjoin v e t n) :
    @algebraMap _ _ _ _ (invertedAdjoinAlgebraRational v e t n) x = invertedAdjoinInclusion v e t n x := rfl
theorem algebraMap_poly_rationalInvertedAdjoin (p : MvPolynomial ι ℤ) :
    @algebraMap _ _ _ _ (polyAlgebraRationalInvertedAdjoin v e t) p = algebraMap (rationalAdjoin (v ∘ e)) (rationalInvertedAdjoin v e t) (polyToRationalAdjoin v e p) := rfl

theorem formallyEtale_rational_of_etale (n : ℕ) (hE : (polyToInvertedAdjoin v e t n).Etale)
    (hinj : Function.Injective (aeval (v ∘ e) : MvPolynomial ι ℤ →ₐ[ℤ] K)) :
    Algebra.FormallyEtale (rationalAdjoin (v ∘ e)) (rationalInvertedAdjoin v e t) := by
  let _ := polyAlgebraInvertedAdjoin v e t n
  let _ := polyAlgebraRationalAdjoin v e
  let _ := invertedAdjoinAlgebraRational v e t n
  let _ := polyAlgebraRationalInvertedAdjoin v e t
  have : IsScalarTower (MvPolynomial ι ℤ) (rationalAdjoin (v ∘ e)) (rationalInvertedAdjoin v e t) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (MvPolynomial ι ℤ) (invertedAdjoin v e t n) (rationalInvertedAdjoin v e t) :=
    IsScalarTower.of_algebraMap_eq fun p => by
      rw [algebraMap_poly_rationalInvertedAdjoin, algebraMap_poly_invertedAdjoin, algebraMap_invertedAdjoin_rational]
      apply Subtype.ext
      rw [algebraMap_rationalInvertedAdjoin_coe, invertedAdjoinInclusion_apply, polyToInvertedAdjoin_apply, polyToRationalAdjoin_apply]
  have : Algebra.Etale (MvPolynomial ι ℤ) (invertedAdjoin v e t n) := RingHom.etale_algebraMap.1 hE
  have : IsLocalization (nonzeroIntegerImages (MvPolynomial ι ℤ)) (rationalAdjoin (v ∘ e)) := by
    refine isLocalization_intNonZeroDivisors_of (fun p q h => hinj ?_) (is_unit_int_cast_of_inv_mem _ (int_inv_mem_rationalAdjoin v e)) fun x => ?_
    · rw [algebraMap_poly_rationalAdjoin, algebraMap_poly_rationalAdjoin] at h
      have h' := congrArg Subtype.val h
      rwa [polyToRationalAdjoin_apply, polyToRationalAdjoin_apply] at h'
    · obtain ⟨p, m, hm, h⟩ := exists_int_mul_eq_aeval_of_mem (v ∘ e) x.2
      refine ⟨p, m, hm, ?_⟩
      rw [algebraMap_poly_rationalAdjoin]
      apply Subtype.ext
      rw [polyToRationalAdjoin_apply, ← h]
      push_cast
      rfl
  have : IsLocalization ((nonzeroIntegerImages (MvPolynomial ι ℤ)).map (algebraMap (MvPolynomial ι ℤ) (invertedAdjoin v e t n)))
      (rationalInvertedAdjoin v e t) := by
    rw [map_intNonZeroDivisors_eq]
    refine isLocalization_intNonZeroDivisors_of (fun x y h => ?_) (is_unit_int_cast_of_inv_mem _ (int_inv_mem_rationalInvertedAdjoin v e t)) fun x => ?_
    · rw [algebraMap_invertedAdjoin_rational, algebraMap_invertedAdjoin_rational] at h
      have h' := congrArg Subtype.val h
      rw [invertedAdjoinInclusion_apply, invertedAdjoinInclusion_apply] at h'
      exact Subtype.ext h'
    · obtain ⟨c, hc, m, hm, h⟩ := exists_int_mul_mem_invertedAdjoin v e t n x.2
      refine ⟨⟨c, hc⟩, m, hm, ?_⟩
      rw [algebraMap_invertedAdjoin_rational]
      apply Subtype.ext
      rw [invertedAdjoinInclusion_apply]
      push_cast
      exact h
  exact Algebra.FormallyEtale.localization_map (S := invertedAdjoin v e t n) (nonzeroIntegerImages (MvPolynomial ι ℤ))

theorem formallyUnramified_of_rational (n : ℕ)
    [Algebra.FormallySmooth (adjoinWithInverse n (v ∘ e)) (invertedAdjoin v e t n)]
    [Algebra.FormallyUnramified (rationalAdjoin (v ∘ e)) (rationalInvertedAdjoin v e t)] :
    Algebra.FormallyUnramified (adjoinWithInverse n (v ∘ e)) (invertedAdjoin v e t n) := by
  let _ := adjoinWithInverseAlgebraRational v e n
  let _ := invertedAdjoinAlgebraRational v e t n
  let _ := adjoinWithInverseAlgebraInverted v e t n
  have : IsScalarTower (adjoinWithInverse n (v ∘ e)) (rationalAdjoin (v ∘ e)) (rationalInvertedAdjoin v e t) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower (adjoinWithInverse n (v ∘ e)) (invertedAdjoin v e t n) (rationalInvertedAdjoin v e t) :=
    IsScalarTower.of_algebraMap_eq fun p => by
      rw [algebraMap_adjoinWithInverse_inverted, algebraMap_invertedAdjoin_rational]
      apply Subtype.ext
      rw [algebraMap_rationalInvertedAdjoin_coe, invertedAdjoinInclusion_apply, adjoinWithInverseInclusion_apply, algebraMap_invertedAdjoin_coe]
  have : IsLocalization (nonzeroIntegerImages (adjoinWithInverse n (v ∘ e))) (rationalAdjoin (v ∘ e)) := by
    refine isLocalization_intNonZeroDivisors_of (fun x y h => ?_) (is_unit_int_cast_of_inv_mem _ (int_inv_mem_rationalAdjoin v e)) fun x => ?_
    · rw [algebraMap_adjoinWithInverse_rational, algebraMap_adjoinWithInverse_rational] at h
      have h' := congrArg Subtype.val h
      rw [adjoinWithInverseInclusion_apply, adjoinWithInverseInclusion_apply] at h'
      exact Subtype.ext h'
    obtain ⟨p, m, hm, h⟩ := exists_int_mul_eq_aeval_of_mem (v ∘ e) x.2
    refine ⟨(⟨aeval (v ∘ e) p, aeval_mem_subring5 (adjoinWithInverse n (v ∘ e))
      (fun i => Subring.subset_closure (Set.mem_insert_of_mem _ ⟨i, rfl⟩)) p⟩ : adjoinWithInverse n (v ∘ e)),
      m, hm, ?_⟩
    rw [algebraMap_adjoinWithInverse_rational]
    apply Subtype.ext
    rw [adjoinWithInverseInclusion_apply]
    push_cast
    exact h
  have : IsLocalization (Algebra.algebraMapSubmonoid (invertedAdjoin v e t n) (nonzeroIntegerImages (adjoinWithInverse n (v ∘ e))))
      (rationalInvertedAdjoin v e t) := by
    change IsLocalization ((nonzeroIntegerImages (adjoinWithInverse n (v ∘ e))).map (algebraMap (adjoinWithInverse n (v ∘ e)) (invertedAdjoin v e t n)))
      (rationalInvertedAdjoin v e t)
    rw [map_intNonZeroDivisors_eq]
    refine isLocalization_intNonZeroDivisors_of (fun x y h => ?_) (is_unit_int_cast_of_inv_mem _ (int_inv_mem_rationalInvertedAdjoin v e t)) fun x => ?_
    · rw [algebraMap_invertedAdjoin_rational, algebraMap_invertedAdjoin_rational] at h
      have h' := congrArg Subtype.val h
      rw [invertedAdjoinInclusion_apply, invertedAdjoinInclusion_apply] at h'
      exact Subtype.ext h'
    obtain ⟨c, hc, m, hm, h⟩ := exists_int_mul_mem_invertedAdjoin v e t n x.2
    refine ⟨⟨c, hc⟩, m, hm, ?_⟩
    rw [algebraMap_invertedAdjoin_rational]
    apply Subtype.ext
    rw [invertedAdjoinInclusion_apply]
    push_cast
    exact h
  have hloc : IsLocalizedModule (nonzeroIntegerImages (adjoinWithInverse n (v ∘ e)))
      ((KaehlerDifferential.map (adjoinWithInverse n (v ∘ e)) (rationalAdjoin (v ∘ e)) (invertedAdjoin v e t n)
        (rationalInvertedAdjoin v e t)).restrictScalars (adjoinWithInverse n (v ∘ e))) := inferInstance
  suffices h : ∀ x : Ω[invertedAdjoin v e t n⁄adjoinWithInverse n (v ∘ e)], x = 0 from
    ⟨⟨fun x y => (h x).trans (h y).symm⟩⟩
  intro x
  obtain ⟨c, hc⟩ := hloc.exists_of_eq (x₁ := x) (x₂ := 0)
    (@Subsingleton.elim _ Algebra.FormallyUnramified.subsingleton_kaehlerDifferential _ _)
  obtain ⟨_, m, hm, rfl⟩ := c
  have hm0 : m ≠ 0 := nonZeroDivisors.ne_zero hm
  have hz : m • x = 0 := by
    rw [smul_zero] at hc
    have hc' : (Int.castRingHom (adjoinWithInverse n (v ∘ e)) m) • x = 0 := hc
    rwa [eq_intCast, Int.cast_smul_eq_zsmul] at hc'
  have hS : ((m : invertedAdjoin v e t n)) ∈ nonZeroDivisors (invertedAdjoin v e t n) := by
    refine mem_nonZeroDivisors_of_ne_zero fun h => hm0 ?_
    have := congrArg Subtype.val h
    push_cast at this
    exact_mod_cast this
  refine Module.Flat.isSMulRegular_of_nonZeroDivisors hS ?_
  change (m : invertedAdjoin v e t n) • x = (m : invertedAdjoin v e t n) • 0
  rw [smul_zero, Int.cast_smul_eq_zsmul]
  exact hz

end Rational


end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization.EtaleLocalization
