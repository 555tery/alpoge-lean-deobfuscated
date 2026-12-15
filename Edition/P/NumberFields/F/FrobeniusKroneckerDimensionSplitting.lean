/- Reading edition
Defines Frobenius-power Vandermonde matrices for residue maps of number rings and shows
that Kronecker-lifted maps of stable submodules split dimension as a sum over separated
eigencharacters.
-/

import P.NumberFields.S.ScalarExtensionAndWittReductionData

noncomputable section
namespace ArithmeticCore.NumberFields.ReductionPreservesDimension2
open NumberField Module

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {K : Type} [Field K]

def leftMulMatrixCast (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (c : 𝓞 𝔽) :
    Matrix (Fin (finrank ℚ 𝔽)) (Fin (finrank ℚ 𝔽)) K :=
  (Algebra.leftMulMatrix ω c).map (Int.cast : ℤ → K)

def frobeniusVandermonde (P : ℕ) (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (τ : 𝓞 𝔽 →+* K) (f : ℕ) :
    Matrix (Fin f) (Fin (finrank ℚ 𝔽)) K :=
  Matrix.of fun i j => τ (ω j) ^ P ^ (i : ℕ)

variable (P : ℕ) [Fact P.Prime] [CharP K P]

include P in
private theorem ker_ne_bot (τ : 𝓞 𝔽 →+* K) : RingHom.ker τ ≠ ⊥ := by
  intro h
  have hP : ((P : ℕ) : 𝓞 𝔽) ∈ RingHom.ker τ := by
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  rw [h, Ideal.mem_bot] at hP
  exact (Fact.out : P.Prime).ne_zero (by exact_mod_cast hP)

private theorem ker_isMaximal {τ : 𝓞 𝔽 →+* K} (hτ : RingHom.ker τ ≠ ⊥) :
    (RingHom.ker τ).IsMaximal :=
  have := RingHom.ker_isPrime τ
  Ring.HasFiniteQuotients.maximalOfPrime hτ

private theorem finite_quotient_ker {τ : 𝓞 𝔽 →+* K} (hτ : RingHom.ker τ ≠ ⊥) :
    Finite (𝓞 𝔽 ⧸ RingHom.ker τ) :=
  Ring.HasFiniteQuotients.finiteQuotient hτ

omit [NumberField 𝔽] [Fact P.Prime] in
private theorem charP_quotient_ker (τ : 𝓞 𝔽 →+* K) : CharP (𝓞 𝔽 ⧸ RingHom.ker τ) P where
  cast_eq_zero_iff x := by
    rw [← map_eq_zero_iff _ (RingHom.kerLift_injective τ), map_natCast, CharP.cast_eq_zero_iff K P]

theorem card_residue_eq_prime_pow (τ : 𝓞 𝔽 →+* K) : ∃ f : ℕ, 0 < f ∧ Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) =
    P ^ f := by
  have := ker_isMaximal (ker_ne_bot P τ)
  let := Ideal.Quotient.field (RingHom.ker τ)
  have := finite_quotient_ker (ker_ne_bot P τ)
  have := charP_quotient_ker P τ
  let := Fintype.ofFinite (𝓞 𝔽 ⧸ RingHom.ker τ)
  obtain ⟨n, -, hn⟩ := FiniteField.card (𝓞 𝔽 ⧸ RingHom.ker τ) P
  exact ⟨n, n.pos, by rw [Nat.card_eq_fintype_card, hn]⟩

theorem exists_distinct_frobenius_powers (τ : 𝓞 𝔽 →+* K) {f : ℕ} (hf : Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) = P ^ f)
    {i j : ℕ}
    (hi : i < f) (hj : j < f) (hij : i ≠ j) : ∃ c, τ c ^ P ^ i ≠ τ c ^ P ^ j := by
  by_contra! h
  wlog hlt : i < j generalizing i j
  · exact this hj hi hij.symm (fun c => (h c).symm) (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  have := ker_isMaximal (ker_ne_bot P τ)
  let := Ideal.Quotient.field (RingHom.ker τ)
  have := finite_quotient_ker (ker_ne_bot P τ)
  have := charP_quotient_ker P τ
  have : ExpChar (𝓞 𝔽 ⧸ RingHom.ker τ) P := ExpChar.prime Fact.out
  let := Fintype.ofFinite (𝓞 𝔽 ⧸ RingHom.ker τ)
  have hR : ∀ x : 𝓞 𝔽 ⧸ RingHom.ker τ, x ^ P ^ (j - i) = x := by
    intro x
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply (iterateFrobenius (𝓞 𝔽 ⧸ RingHom.ker τ) P i).injective
    apply RingHom.kerLift_injective τ
    rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le,
      map_pow, map_pow, RingHom.kerLift_mk]
    exact (h c).symm
  have hP : 1 < P := (Fact.out : P.Prime).one_lt
  have hNonzero := FiniteField.X_pow_card_pow_sub_X_ne_zero (𝓞 𝔽 ⧸ RingHom.ker τ)
      (Nat.sub_ne_zero_of_lt hlt) hP
  have hle := Polynomial.card_le_degree_of_subset_roots (Z := Finset.univ)
    (p := (Polynomial.X ^ P ^ (j - i) - Polynomial.X : Polynomial (𝓞 𝔽 ⧸ RingHom.ker τ)))
    (fun x _ => (Polynomial.mem_roots hNonzero).2 (by simp [hR x]))
  rw [FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ (Nat.sub_ne_zero_of_lt hlt) hP,
      Finset.card_univ,
    ← Nat.card_eq_fintype_card, hf] at hle
  exact absurd hle (not_le.mpr (Nat.pow_lt_pow_right hP (by omega)))

end ArithmeticCore.NumberFields.ReductionPreservesDimension2

end

namespace ArithmeticCore.NumberFields.ReductionPreservesDimension2
open NumberField Module

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {K : Type} [Field K] (P : ℕ) [Fact P.Prime]
  [CharP K P]

private theorem not_dvd_absNorm_of_coprime {J : Ideal (𝓞 𝔽)} (hJNonneg : J ≠ ⊥)
    (hIndexJ : J ⊔ Ideal.span {(P : 𝓞 𝔽)} = ⊤) : ¬ P ∣ Ideal.absNorm J := by
  intro hdvd
  have hNonzero : Nat.card (𝓞 𝔽 ⧸ J) ≠ 0 := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact fun h => hJNonneg (Ideal.absNorm_eq_zero_iff.mp h)
  have : Finite (𝓞 𝔽 ⧸ J) := Nat.finite_of_card_ne_zero hNonzero
  let : Fintype (𝓞 𝔽 ⧸ J) := Fintype.ofFinite _
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] at hdvd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card P hdvd
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hPy : (P : 𝓞 𝔽) * y ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_natCast, ← nsmul_eq_mul, ← hx,
        addOrderOf_nsmul_eq_zero]
  have h1 : (1 : 𝓞 𝔽) ∈ J ⊔ Ideal.span {(P : 𝓞 𝔽)} := hIndexJ ▸ Submodule.mem_top
  obtain ⟨j, hj, z, hz, hSumEq⟩ := Submodule.mem_sup.mp h1
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have hy : y ∈ J := by
    have : y = y * j + (P * y) * w := by
      calc y = y * (j + w * P) := by rw [hSumEq, mul_one]
        _ = y * j + (P * y) * w := by ring
    rw [this]
    exact J.add_mem (J.mul_mem_left y hj) (J.mul_mem_right w hPy)
  have h0 : Ideal.Quotient.mk J y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
  rw [h0, addOrderOf_zero] at hx
  exact (Fact.out : P.Prime).one_lt.ne hx

omit [Fact P.Prime] in
private theorem absNorm_span_prime_eq :
    Ideal.absNorm (Ideal.span {(P : 𝓞 𝔽)}) = P ^ finrank ℚ 𝔽 := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]

private theorem span_prime_ne_bot_ne_top :
    Ideal.span {(P : 𝓞 𝔽)} ≠ ⊥ ∧ Ideal.span {(P : 𝓞 𝔽)} ≠ ⊤ := by
  have hd : 0 < finrank ℚ 𝔽 := finrank_pos
  have hP1 := (Fact.out : P.Prime).one_lt
  constructor
  · intro h
    have := absNorm_span_prime_eq (𝔽 := 𝔽) P
    rw [h, Ideal.absNorm_bot] at this
    exact (pow_ne_zero _ (by omega : P ≠ 0)) this.symm
  · intro h
    have := absNorm_span_prime_eq (𝔽 := 𝔽) P
    rw [h, Ideal.absNorm_top] at this
    exact (Nat.one_lt_pow hd.ne' hP1).ne this

private theorem exists_elem_same_padicVal_norm {I : Ideal (𝓞 𝔽)} (hI : I ≠ ⊥) :
    ∃ x ∈ I, x ≠ 0 ∧
      padicValNat P (Ideal.absNorm (Ideal.span {x})) = padicValNat P (Ideal.absNorm I) := by
  obtain ⟨hPb, hPSpec⟩ := span_prime_ne_bot_ne_top (𝔽 := 𝔽) P
  have hIP : I * Ideal.span {(P : 𝓞 𝔽)} ≠ 0 := mul_ne_zero hI hPb
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_sup_span_eq Ideal.mul_le_left hIP
  have hxI : Ideal.span {x} ≤ I := hx ▸ le_sup_right
  obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr hxI
  have hcop : Ideal.span {(P : 𝓞 𝔽)} ⊔ L = ⊤ := by
    apply mul_left_cancel₀ hI
    rw [Ideal.mul_sup, ← hL, hx, Ideal.mul_top]
  have hx0 : x ≠ 0 := by
    rintro rfl
    have hLBot : L = ⊥ := by
      rw [Set.singleton_zero, Ideal.span_zero] at hL
      exact (mul_eq_zero.mp hL.symm).resolve_left hI
    rw [hLBot, sup_bot_eq] at hcop
    exact hPSpec hcop
  have hLBot : L ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hL
    exact hx0 hL
  refine ⟨x, hxI (Ideal.mem_span_singleton_self x), hx0, ?_⟩
  have hnI : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  have hNormNe : Ideal.absNorm L ≠ 0 := fun h => hLBot (Ideal.absNorm_eq_zero_iff.mp h)
  have hnd : ¬ P ∣ Ideal.absNorm L :=
    not_dvd_absNorm_of_coprime P hLBot (by rw [sup_comm]; exact hcop)
  rw [hL, map_mul, padicValNat.mul hnI hNormNe, padicValNat.eq_zero_of_not_dvd hnd, add_zero]

theorem exists_uniformizer_and_annihilator (τ : 𝓞 𝔽 →+* K) {f : ℕ} (hf : Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) = P ^ f)
    (hP : (P : 𝓞 𝔽) ∉ RingHom.ker τ ^ 2) :
    ∃ a b : 𝓞 𝔽, a ≠ 0 ∧ b ≠ 0 ∧ τ a = 0 ∧ padicValInt P (Algebra.norm ℤ a) ≤ f ∧
      padicValInt P (Algebra.norm ℤ b) + f ≤ finrank ℚ 𝔽 ∧
      ∀ c ∈ RingHom.ker τ, b * c ∈ Ideal.span {(P : 𝓞 𝔽)} := by
  obtain ⟨hPb, -⟩ := span_prime_ne_bot_ne_top (𝔽 := 𝔽) P
  have hPKer : (P : 𝓞 𝔽) ∈ RingHom.ker τ := by
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  have hle : Ideal.span {(P : 𝓞 𝔽)} ≤ RingHom.ker τ := (Ideal.span_singleton_le_iff_mem _).mpr hPKer
  have hKerNe : RingHom.ker τ ≠ ⊥ := fun h => hPb (le_bot_iff.mp (h ▸ hle))
  have hnorm : Ideal.absNorm (RingHom.ker τ) = P ^ f := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, hf]
  have hWitness : ∀ x : 𝓞 𝔽, padicValInt P (Algebra.norm ℤ x) =
      padicValNat P (Ideal.absNorm (Ideal.span {x})) := by
    intro x
    rw [Ideal.absNorm_span_singleton]
    rfl
  obtain ⟨a, ha, ha0, hav⟩ := exists_elem_same_padicVal_norm P hKerNe
  obtain ⟨J, hIndexJ⟩ := Ideal.dvd_iff_le.mpr hle
  have hJNonneg : J ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot] at hIndexJ
    exact hPb hIndexJ
  obtain ⟨b, hb, hbNonzero, hbv⟩ := exists_elem_same_padicVal_norm P hJNonneg
  refine ⟨a, b, ha0, hbNonzero, (RingHom.mem_ker).mp ha, ?_, ?_, ?_⟩
  · rw [hWitness, hav, hnorm, padicValNat.prime_pow]
  · have hJNormNe : Ideal.absNorm J ≠ 0 := fun h => hJNonneg (Ideal.absNorm_eq_zero_iff.mp h)
    have hValEq := congrArg (padicValNat P) (absNorm_span_prime_eq (𝔽 := 𝔽) P)
    rw [hIndexJ, map_mul, hnorm, padicValNat.mul (pow_ne_zero _ (Fact.out : P.Prime).ne_zero) hJNormNe,
      padicValNat.prime_pow, padicValNat.prime_pow] at hValEq
    rw [hWitness, hbv]
    omega
  · intro c hc
    rw [hIndexJ, mul_comm b c]
    exact Ideal.mul_mem_mul hc hb

end ArithmeticCore.NumberFields.ReductionPreservesDimension2

namespace ArithmeticCore.NumberFields.ReductionPreservesDimension2
open NumberField Module

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {K : Type} [Field K] (P : ℕ) [Fact P.Prime]
  [CharP K P]

theorem leftMulMatrix_factor_vandermonde (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (τ : 𝓞 𝔽 →+* K) {f : ℕ}
    (hf : Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) = P ^ f) {b : 𝓞 𝔽}
    (hb : ∀ c ∈ RingHom.ker τ, b * c ∈ Ideal.span {(P : 𝓞 𝔽)}) :
    ∃ C : Matrix (Fin (finrank ℚ 𝔽)) (Fin f) K, leftMulMatrixCast ω b = C * frobeniusVandermonde P ω τ f := by
  classical
  let I : Ideal (𝓞 𝔽) := RingHom.ker τ
  let kerLiftHom : 𝓞 𝔽 ⧸ I →+* K := RingHom.kerLift τ
  have hKerLiftInj : Function.Injective kerLiftHom := RingHom.kerLift_injective τ
  have : CharP (𝓞 𝔽 ⧸ I) P := ⟨fun x => by
    rw [← map_eq_zero_iff kerLiftHom hKerLiftInj, map_natCast, CharP.cast_eq_zero_iff K P]⟩
  have hP : 1 < P := (Fact.out : P.Prime).one_lt
  have : Finite (𝓞 𝔽 ⧸ I) := Nat.finite_of_card_ne_zero (by rw [hf]; positivity)
  let : Fintype (𝓞 𝔽 ⧸ I) := Fintype.ofFinite _
  let : Algebra (ZMod P) (𝓞 𝔽 ⧸ I) := ZMod.algebra _ P
  let : Algebra (ZMod P) K := ZMod.algebra _ P
  have hdim : Module.finrank (ZMod P) (𝓞 𝔽 ⧸ I) = f := by
    have h := Module.card_eq_pow_finrank (K := ZMod P) (V := 𝓞 𝔽 ⧸ I)
    rw [ZMod.card, ← Nat.card_eq_fintype_card, hf] at h
    exact (Nat.pow_right_injective hP h).symm
  let e := (Module.finBasis (ZMod P) (𝓞 𝔽 ⧸ I)).constr K (M' := K)
  have : FiniteDimensional K ((𝓞 𝔽 ⧸ I) →ₗ[ZMod P] K) := LinearEquiv.finiteDimensional e
  have hrank : Module.finrank K ((𝓞 𝔽 ⧸ I) →ₗ[ZMod P] K) = f := by
    rw [← e.finrank_eq, Module.finrank_fin_fun, hdim]
  let ψ : Fin f → (𝓞 𝔽 ⧸ I →+* K) := fun k => (iterateFrobenius K P k).comp kerLiftHom
  let χ : Fin f → ((𝓞 𝔽 ⧸ I) →ₗ[ZMod P] K) := fun k => (ψ k).toAddMonoidHom.toZModLinearMap P
  have hψ : ∀ k (c : 𝓞 𝔽), ψ k (Ideal.Quotient.mk I c) = τ c ^ P ^ (k : ℕ) := fun k c => by
    simp only [ψ, RingHom.comp_apply, iterateFrobenius_def]
    rfl
  have hinj : Function.Injective fun k => ((ψ k : 𝓞 𝔽 ⧸ I →+* K) : 𝓞 𝔽 ⧸ I →* K) := by
    intro i j hij
    by_contra hNonzero
    obtain ⟨c, hc⟩ := exists_distinct_frobenius_powers P τ hf i.isLt j.isLt (fun h => hNonzero (Fin.ext h))
    have := DFunLike.congr_fun hij (Ideal.Quotient.mk I c)
    change ψ i (Ideal.Quotient.mk I c) = ψ j (Ideal.Quotient.mk I c) at this
    rw [hψ, hψ] at this
    exact hc this
  have hind : LinearIndependent K χ := by
    have h1 := (linearIndependent_monoidHom (𝓞 𝔽 ⧸ I) K).comp _ hinj
    refine LinearIndependent.of_comp (LinearMap.ltoFun (ZMod P) (𝓞 𝔽 ⧸ I) K K) ?_
    convert h1 using 1
    ext k x
    rfl
  have htop := hind.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hrank])
  let g : Fin (finrank ℚ 𝔽) → (𝓞 𝔽 →ₗ[ℤ] K) := fun i =>
    ((Int.castAddHom K).comp ((Finsupp.applyAddHom i).comp
      (ω.repr.toAddMonoidHom.comp (AddMonoidHom.mulLeft b)))).toIntLinearMap
  have hg : ∀ i c, g i c = ((ω.repr (b * c) i : ℤ) : K) := fun i c => rfl
  have hIdealLeKer : ∀ i, I.restrictScalars ℤ ≤ LinearMap.ker (g i) := by
    intro i c hc
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hb c hc)
    rw [LinearMap.mem_ker, hg, ← ha, mul_comm, ← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply,
      nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul]
  let row : Fin (finrank ℚ 𝔽) → ((𝓞 𝔽 ⧸ I) →ₗ[ZMod P] K) := fun i =>
    (((I.restrictScalars ℤ).liftQ (g i) (hIdealLeKer i)).comp
      (Submodule.Quotient.restrictScalarsEquiv ℤ
          I).symm.toLinearMap).toAddMonoidHom.toZModLinearMap P
  have hRowEq : ∀ i c, row i (Ideal.Quotient.mk I c) = ((ω.repr (b * c) i : ℤ) : K) := fun i c => rfl
  have hmem : ∀ i, ∃ C : Fin f → K, ∑ k, C k • χ k = row i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun K).mp (htop ▸ Submodule.mem_top)
  choose C hC using hmem
  refine ⟨Matrix.of C, ?_⟩
  ext i j
  have h := LinearMap.congr_fun (hC i) (Ideal.Quotient.mk I (ω j))
  rw [hRowEq, LinearMap.sum_apply] at h
  simp only [leftMulMatrixCast, frobeniusVandermonde, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
      Matrix.mul_apply,
    Matrix.of_apply, ← h, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hψ]
  rfl

end ArithmeticCore.NumberFields.ReductionPreservesDimension2

section

open scoped Kronecker
noncomputable section
namespace ArithmeticCore.NumberFields.ReductionPreservesDimension2
open AuxiliaryTheory Matrix

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq ι]

def blockDiagonalMatrix (ι : Type) [DecidableEq ι] (v : n → K) : Matrix ι (ι × n) K :=
  Matrix.of fun k i => if k = i.1 then v i.2 else 0

def BoundedTensorSublattice (X : M.Sub (ι × n)) (T : Matrix n n K) : Prop :=
  X.map ((1 : Matrix ι ι K) ⊗ₖ T) ≤ X

theorem map_add_le_sup {κ μ : Type} [Fintype κ] [Fintype μ] (t t' : Matrix κ μ K) (X : M.Sub μ) :
    X.map (t + t') ≤ X.map t ⊔ X.map t' := by
  rintro _ ⟨x, hx, rfl⟩
  rw [arithmeticAction_add_apply]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

theorem map_smul_matrix_le {κ μ : Type} [Fintype κ] [Fintype μ] (s : K) (t : Matrix κ μ K) (X : M.Sub μ) :
    X.map (s • t) ≤ X.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [arithmeticAction_smul_apply]
  exact Submodule.smul_mem _ s ⟨x, hx, rfl⟩

theorem boundedTensor_one [DecidableEq n] (X : M.Sub (ι × n)) : BoundedTensorSublattice X 1 := by
  rw [BoundedTensorSublattice, one_kronecker_one, SubmoduleModel.Sub.map_one2]

theorem BoundedTensorSublattice.add {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : BoundedTensorSublattice X T) (h' : BoundedTensorSublattice X T') :
    BoundedTensorSublattice X (T + T') := by
  rw [BoundedTensorSublattice, kronecker_add]
  exact (map_add_le_sup _ _ X).trans (sup_le h h')

theorem BoundedTensorSublattice.smul {X : M.Sub (ι × n)} {T : Matrix n n K} (h : BoundedTensorSublattice X T) (s : K) :
    BoundedTensorSublattice X (s • T) := by
  rw [BoundedTensorSublattice, kronecker_smul]
  exact (map_smul_matrix_le s _ X).trans h

theorem one_kronecker_mul {a b c : Type} [Fintype b] (T : Matrix a b K) (T' : Matrix b c K) :
    (1 : Matrix ι ι K) ⊗ₖ (T * T') = ((1 : Matrix ι ι K) ⊗ₖ T) * ((1 : Matrix ι ι K) ⊗ₖ T') := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem BoundedTensorSublattice.mul {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : BoundedTensorSublattice X T) (h' : BoundedTensorSublattice X T') :
    BoundedTensorSublattice X (T * T') := by
  rw [BoundedTensorSublattice, one_kronecker_mul, ← SubmoduleModel.Sub.map_map2]
  exact (SubmoduleModel.Sub.map_mono2 _ h').trans h

section Kronecker3
variable {f : ℕ} (V : Matrix (Fin f) n K)

theorem vandermonde_mul_one [DecidableEq n] : V * (1 : Matrix n n K) =
    diagonal (fun _ : Fin f => (1 : K)) * V := by
  rw [Matrix.mul_one, diagonal_one, Matrix.one_mul]

theorem intertwine_mul {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A * B) = diagonal (fun k => a k * b k) * V := by
  rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, diagonal_mul_diagonal]

theorem intertwine_add {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A + B) = diagonal (fun k => a k + b k) * V := by
  rw [Matrix.mul_add, hA, hB, ← Matrix.add_mul, diagonal_add]

theorem intertwine_smul (s : K) {A : Matrix n n K} {a : Fin f → K} (hA : V * A = diagonal a * V) :
    V * (s • A) = diagonal (fun k => s * a k) * V := by
  rw [Matrix.mul_smul, hA, ← Matrix.smul_mul]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]

end Kronecker3

variable {R : Type} (ρ : R → Matrix n n K) {f : ℕ} (V : Matrix (Fin f) n K) (χ : Fin f → R → K)
  (c : Fin f → Fin f → R)

theorem exists_diagonal_projector [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, BoundedTensorSublattice X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V)
    (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j))
    (i : Fin f) : ∃ D, BoundedTensorSublattice X D ∧ V * D = diagonal (Pi.single i (1 : K)) * V := by
  classical
  let g : Fin f → Fin f → K := fun j k =>
      (χ i (c i j) - χ j (c i j))⁻¹ * (χ k (c i j) + -χ j (c i j) * 1)
  have key : ∀ s : Finset (Fin f), ∃ D, BoundedTensorSublattice X D ∧ V * D =
      diagonal (fun k => ∏ j ∈ s, g j k) * V := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, boundedTensor_one X, by simp⟩
    | insert j s hj ih =>
      obtain ⟨D, hD, hDLe24⟩ := ih
      have h1 := intertwine_add V (hχ (c i j)) (intertwine_smul V (-χ j (c i j)) (vandermonde_mul_one V))
      have h2 := intertwine_mul V (intertwine_smul V (χ i (c i j) - χ j (c i j))⁻¹ h1) hDLe24
      refine ⟨_, (((hX _).add ((boundedTensor_one X).smul _)).smul _).mul hD, h2.trans ?_⟩
      congr 2
      funext k
      rw [Finset.prod_insert hj]
  obtain ⟨D, hD, hDLe24⟩ := key (Finset.univ.erase i)
  refine ⟨D, hD, hDLe24.trans ?_⟩
  congr 2
  funext k
  by_cases hk : k = i
  · subst hk
    rw [Pi.single_eq_same]
    refine Finset.prod_eq_one fun j hj => ?_
    have hNonzero := sub_ne_zero.2 (hc k j (Finset.ne_of_mem_erase hj).symm)
    simp only [g, mul_one, ← sub_eq_add_neg]
    exact inv_mul_cancel₀ hNonzero
  · rw [Pi.single_eq_of_ne hk]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩) (by simp [g])

theorem kronecker_action_apply (x : ι × n → M.W) (k : ι) (i : Fin f) :
    act2 M.W ((1 : Matrix ι ι K) ⊗ₖ V) x (k, i) = act2 M.W (blockDiagonalMatrix ι (V i)) x k := by
  simp only [arithmeticAction_apply, kroneckerMap_apply, blockDiagonalMatrix, of_apply, one_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

omit [Fintype ι] [Fintype n] in
theorem blockDiagonalMatrix_smul (s : K) (v : n → K) : blockDiagonalMatrix ι (fun l => s * v l) = s • blockDiagonalMatrix ι v := by
  ext k p
  simp only [blockDiagonalMatrix, of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem map_kronecker_eq_stack [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, BoundedTensorSublattice X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V)
    (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    X.map ((1 : Matrix ι ι K) ⊗ₖ V) = SubmoduleModel.Sub.stack fun i => X.map (blockDiagonalMatrix ι (V i)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine SubmoduleModel.Sub.mem_pi2.2 fun i => ⟨x, hx, ?_⟩
    funext k
    exact (kronecker_action_apply V x k i).symm
  · intro z hz
    have hz' := fun i => SubmoduleModel.Sub.mem_pi2.1 hz i
    choose y hy hyz using hz'
    choose D hD hDLe24 using exists_diagonal_projector ρ V χ c X hX hχ hc
    refine ⟨∑ i, act2 M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i),
      Submodule.sum_mem _ fun i _ => hD i ⟨y i, hy i, rfl⟩, ?_⟩
    funext ⟨k, j⟩
    rw [map_sum, Finset.sum_apply]
    have e : ∀ i, act2 M.W ((1 : Matrix ι ι K) ⊗ₖ V) (act2 M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i))
        (k, j) =
        (Pi.single i (1 : K) : Fin f → K) j • act2 M.W (blockDiagonalMatrix ι (V j)) (y i) k := by
      intro i
      have row : (diagonal (Pi.single i (1 : K)) * V) j = fun l =>
          (Pi.single i (1 : K) : Fin f → K) j * V j l :=
        funext fun l => diagonal_mul _ _ _ _
      rw [← arithmeticAction_mul_apply, ← one_kronecker_mul, hDLe24 i, kronecker_action_apply, row, blockDiagonalMatrix_smul, arithmeticAction_smul_apply,
          Pi.smul_apply]
    simp only [e]
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne' hi, zero_smul]) (by simp),
      Pi.single_eq_same, one_smul, hyz j]

theorem dim_map_kronecker_eq_sum [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, BoundedTensorSublattice X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V)
    (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    FiniteRankModel.size2 (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) = ∑ i, FiniteRankModel.size2 (X.map (blockDiagonalMatrix ι (V i))) := by
  rw [map_kronecker_eq_stack ρ V χ c X hX hχ hc, FiniteRankModel.dim_prod]

theorem dim_map_add_kernel_le (X : M.Sub (ι × n)) {A : Matrix n n K} (hA : V * A = 0)
    (hAX : BoundedTensorSublattice X A) :
    FiniteRankModel.size2 (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) + FiniteRankModel.size2 (X.map ((1 : Matrix ι ι K) ⊗ₖ A)) ≤
        FiniteRankModel.size2 X := by
  have h := FiniteRankModel.dim_eq_map_add_ker ((1 : Matrix ι ι K) ⊗ₖ V) X
  have hle : X.map ((1 : Matrix ι ι K) ⊗ₖ A) ≤ X ⊓ SubmoduleModel.Sub.comap2 ((1 : Matrix ι ι K) ⊗ₖ V) ⊥ := by
    refine le_inf hAX (SubmoduleModel.Sub.map_le_iff_le_comap2.1 ?_)
    rw [SubmoduleModel.Sub.map_map2, ← one_kronecker_mul, hA, kronecker_zero, SubmoduleModel.Sub.map_zero2]
  linarith [FiniteRankModel.dim_strictMono.monotone hle]

theorem dim_map_factored_le {κ : Type} [Fintype κ] (X : M.Sub (ι × n)) {B : Matrix n n K}
    (C : Matrix n κ K)
    (W : Matrix κ n K) (hB : B = C * W) :
    FiniteRankModel.size2 (X.map ((1 : Matrix ι ι K) ⊗ₖ B)) ≤ FiniteRankModel.size2 (X.map ((1 : Matrix ι ι K) ⊗ₖ W)) := by
  rw [hB, one_kronecker_mul, ← SubmoduleModel.Sub.map_map2]
  exact FiniteRankModel.dim_map_le _ _

end ArithmeticCore.NumberFields.ReductionPreservesDimension2

end

end
