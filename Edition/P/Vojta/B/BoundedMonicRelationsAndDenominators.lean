/- Reading edition
Combines bounded span and quotient representations, clears their denominators and controls
the coefficients of monic polynomial relations over a generated field.
-/

module

public import P.Vojta.E.EffectiveFieldReductionStatements
public import P.Arithmetic.S.SmallPolynomialClosureEstimates

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Field
open MvPolynomial

namespace BoundedMonicRelationStatement

section MainLemmas2

variable {σ : Type}

theorem bounded_mono70 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem bounded_zero (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simp

theorem bounded_zero_one : Bounded2 0 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change ArithmeticCore.UniformSelection.PolyNorms.coeffNatAbsSum5 (1 : MvPolynomial σ ℤ) ≤ 2 ^ 0
  rw [ArithmeticCore.UniformSelection.PolyNorms.SmallPolynomialEstimates.coeff_l1_norm_one]; rfl

theorem bounded_one_X (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change ArithmeticCore.UniformSelection.PolyNorms.coeffNatAbsSum5 (X i : MvPolynomial σ ℤ) ≤ 2 ^ 1
  rw [X, ArithmeticCore.UniformSelection.PolyNorms.SmallPolynomialEstimates.coeff_l1_norm_monomial]; norm_num

theorem bounded_neg2 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) : Bounded2 g (-P) := by
  refine ⟨by rw [totalDegree_neg]; exact hP.1, ?_⟩
  change ArithmeticCore.UniformSelection.PolyNorms.coeffNatAbsSum5 (-P) ≤ 2 ^ g
  rw [ArithmeticCore.UniformSelection.PolyNorms.SmallPolynomialEstimates.coeff_l1_norm_neg]; exact hP.2

theorem bounded_mul19 {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 a P) (hQ : Bounded2 b Q) :
    Bounded2 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (ArithmeticCore.UniformSelection.PolyNorms.SmallPolynomialEstimates.coeff_l1_norm_mul_le P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem bounded_prod8 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {a : ℕ} (hf : ∀ i ∈ s, Bounded2 a (f i)) :
    Bounded2 (s.card * a) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_zero_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact bounded_mul19 (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem bounded_pow {a : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 a P) (k : ℕ) : Bounded2 (k * a) (P ^ k) := by
  simpa using bounded_prod8 (Finset.range k) (fun _ => P) fun _ _ => hP

theorem coeff_sum_C_mul_X_pow {R : Type*} [Semiring R] {d : ℕ} (b : Fin d → R) (j : ℕ) :
    (∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ)).coeff j = if h : j < d then b ⟨j, h⟩ else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩
      (fun k _ hk => ite_eq_right_iff.2 fun e => (hk (Fin.ext e.symm)).elim)
      (fun hn => (hn (Finset.mem_univ _)).elim)]
    simp
  · exact Finset.sum_eq_zero fun k _ => ite_eq_right_iff.2 fun e => (h (by rw [e]; exact k.2)).elim

theorem univariateCoefficientBound_sum_C_mul_X_pow {d g : ℕ} (b : Fin d → MvPolynomial σ ℤ) (hd : d ≤ g) (hb : ∀ k, Bounded2 g (b k)) :
    UnivariateCoefficientBound g (∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ)) := by
  refine ⟨(Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (k.2.le.trans hd)), fun j => ?_⟩
  rw [coeff_sum_C_mul_X_pow]
  split_ifs
  · exact hb _
  · exact bounded_zero g

theorem univariate_bound_monic_sub_sum {d g : ℕ} (b : Fin d → MvPolynomial σ ℤ) (hd : d ≤ g) (hb : ∀ k, Bounded2 g (b k)) :
    UnivariateCoefficientBound g (Polynomial.X ^ d - ∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ)) := by
  refine ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le (by simpa using hd) (univariateCoefficientBound_sum_C_mul_X_pow b hd hb).1),
    fun j => ?_⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, coeff_sum_C_mul_X_pow]
  split_ifs with h₁ h₂
  · omega
  · simpa using bounded_mono70 (Nat.zero_le g) bounded_zero_one
  · simpa using bounded_neg2 (hb _)
  · simpa using bounded_zero g

end MainLemmas2

section CoordinateBounds2

variable {G : ℕ → ℕ}

theorem self_le_apply5 (hG : Good G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem iterate_le_iterate7 (hG : Good G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact self_le_apply5 hG _)

theorem iterate_monotone2 (hG : Good G) (i : ℕ) {b b' : ℕ} (h : b ≤ b') : G^[i] b ≤ G^[i] b' :=
  hG.1.iterate i h

theorem cubic_sum_le_apply (hG : Good G) (n : ℕ) : n + n * n + n * n * n ≤ G n := by
  refine le_trans ?_ (hG.2 n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  calc n + n * n + n * n * n ≤ (n + 2) ^ 3 := by ring_nf; nlinarith
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem sum_first_three_powers_le_next_iterate (hG : Good G) {n i : ℕ} (b : ℕ) (hn : n ≤ G^[i] b) :
    n + n * n + n * n * n ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact le_trans (by gcongr) (cubic_sum_le_apply hG _)

end CoordinateBounds2

section Algebra

theorem algOfSize_mono29 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, bounded_mono70 h hb, hz⟩

theorem is_algebraic_of_injective_map_into {K : Type} [Field K] [CharZero K] {A : Type*} [CommRing A] [Algebra A K]
    (B : IntermediateField ℚ K) (h : ∀ a : A, algebraMap A K a ∈ B) (hinj : Function.Injective (algebraMap A K))
    {x : K} (hx : IsAlgebraic A x) : IsAlgebraic B x := by
  obtain ⟨p, hp, hpx⟩ := hx
  let f : A →+* B := (algebraMap A K).codRestrict B h
  have hf : Function.Injective f := fun a b hab => hinj (congrArg Subtype.val hab)
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).2 hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hpx

theorem is_algebraic_over_base_and_basis (X : DerivationFrame) {γ : Type} (c : γ → X.K) (hc : X.κ = gen c) (x : X.K) :
    IsAlgebraic (gen (Sum.elim c X.T)) x := by
  have hκ : X.κ ≤ gen (Sum.elim c X.T) := by
    rw [hc]
    exact IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨j, rfl⟩; exact ⟨.inl j, rfl⟩)
  have := X.basis.isAlgebraic_field
  have hx : IsAlgebraic (IntermediateField.adjoin X.κ (Set.range X.T)) x := Algebra.IsAlgebraic.isAlgebraic x
  have hle : IntermediateField.adjoin X.κ (Set.range X.T) ≤ IntermediateField.extendScalars hκ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (IntermediateField.mem_extendScalars hκ).2 (IntermediateField.subset_adjoin _ _ ⟨.inr i, rfl⟩)
  exact is_algebraic_of_injective_map_into _ (fun a => (IntermediateField.mem_extendScalars hκ).1 (hle a.2))
    (algebraMap (IntermediateField.adjoin X.κ (Set.range X.T)) X.K).injective hx

theorem mem_span_powers_of_mem_adjoin {L K : Type*} [Field L] [Field K] [Algebra L K] {t x : K} (ht : IsAlgebraic L t) {n : ℕ}
    (hn : (minpoly L t).natDegree ≤ n) (hx : x ∈ IntermediateField.adjoin L {t}) :
    x ∈ Submodule.span L (Set.range fun k : Fin n => t ^ (k : ℕ)) := by
  have hx' : x ∈ Algebra.adjoin L {t} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ht]; exact hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨p, rfl⟩ := hx'
  have hint := ht.isIntegral
  have hlt : (p %ₘ minpoly L t).natDegree < n :=
    (Polynomial.natDegree_modByMonic_lt p (minpoly.monic hint)
      (fun h => by simpa [h] using minpoly.natDegree_pos hint)).trans_le hn
  change Polynomial.aeval t p ∈ _
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval L t),
    Polynomial.aeval_eq_sum_range' hlt]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, ?_⟩, rfl⟩)
  simpa using hi

theorem adjoin_nonzero_smul_eq_adjoin {L K : Type*} [Field L] [Field K] [Algebra L K] (δ : L) (hδ : δ ≠ 0) (t : K) :
    IntermediateField.adjoin L {algebraMap L K δ * t} = IntermediateField.adjoin L {t} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact mul_mem (IntermediateField.algebraMap_mem _ δ) (IntermediateField.mem_adjoin_simple_self L t)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have h := mul_mem (IntermediateField.algebraMap_mem (IntermediateField.adjoin L {algebraMap L K δ * t}) δ⁻¹)
      (IntermediateField.mem_adjoin_simple_self L (algebraMap L K δ * t))
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hδ, map_one, one_mul] at h

end Algebra

section Evaluation

variable {K : Type} [Field K] [CharZero K] {γ ι : Type} (c : γ → K) (x : ι → K)

def evalIntoGeneratedField : MvPolynomial (γ ⊕ ι) ℤ →+* gen (Sum.elim c x) :=
  eval₂Hom (Int.castRingHom _) fun i => ⟨Sum.elim c x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩

theorem map_eval_into_generated_field (P : MvPolynomial (γ ⊕ ι) ℤ) :
    algebraMap (gen (Sum.elim c x)) K (evalIntoGeneratedField c x P) = evaluationHom2 c x P := by
  change algebraMap _ K (MvPolynomial.eval₂ _ _ P) = _
  have h : (algebraMap (gen (Sum.elim c x)) K).comp (Int.castRingHom (gen (Sum.elim c x))) = Int.castRingHom K :=
    RingHom.ext_int _ _
  rw [eval₂_comp_left, h]
  rfl

omit [CharZero K] in
theorem evalParamsVars_eq_aeval (P : MvPolynomial (γ ⊕ ι) ℤ) : evaluationHom2 c x P = aeval (Sum.elim c x) P := by
  rw [evaluationHom2, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem evalCoeffPoly_eq_aeval_map (t : K) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalCoeffPoly c x t a = Polynomial.aeval t (a.map (evalIntoGeneratedField c x)) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map,
    show (algebraMap (gen (Sum.elim c x)) K).comp (evalIntoGeneratedField c x) = evaluationHom2 c x from
      RingHom.ext (map_eval_into_generated_field c x)]
  rfl

end Evaluation

section SelectionBounds

variable {G : ℕ → ℕ}

theorem algOfSize_pow2 (hR : Size2.QuotientClosure G) (E : IndependentParameterField) {N : ℕ} {t : E.K} (ht : AlgOfSize2 N E.y t) {k : ℕ}
    (hk : k ≤ N) : AlgOfSize2 (G N) E.y (t ^ k) :=
  (hR E N Unit).1 (fun _ => t) (t ^ k) (fun _ => ht)
    ⟨X () ^ k, 1, bounded_mono70 (by simpa using hk) (bounded_pow (bounded_one_X ()) k),
      bounded_mono70 (Nat.zero_le N) bounded_zero_one, by simp, by simp⟩

theorem algOfSize_aeval3 (hR : Size2.QuotientClosure G) (E : IndependentParameterField) {N : ℕ} {ι : Type} (v : ι → E.K)
    (hWitness : ∀ i, AlgOfSize2 N E.y (v i)) {P : MvPolynomial ι ℤ} (hP : Bounded2 N P) :
    AlgOfSize2 (G N) E.y (aeval v P) :=
  (hR E N ι).1 v _ hWitness ⟨P, 1, hP, bounded_mono70 (Nat.zero_le N) bounded_zero_one, by simp, by simp⟩

theorem exists_bounded_span_quotients (hG : Good G) (hSp : Size2.Span G) (hQ : Size2.Quot G) (E : IndependentParameterField) {N : ℕ} {γ : Type}
    [Fintype γ] (v : γ → E.K) {n : ℕ} (z : Fin n → E.K) (x : E.K) (hWitness : E.StructuralData N v) (hz : E.StructuralData N z)
    (hx : AlgOfSize2 N E.y x) (hmem : x ∈ Submodule.span (gen v) (Set.range z)) :
    ∃ (a : Fin n → E.K) (p q : Fin n → MvPolynomial γ ℤ), x = ∑ k, a k * z k ∧ ∀ k, Bounded2 (G (G N)) (p k) ∧
      Bounded2 (G (G N)) (q k) ∧ aeval v (q k) ≠ 0 ∧ aeval v (q k) * a k = aeval v (p k) := by
  obtain ⟨a, ha, rfl⟩ := hSp E N γ (Fin n) v z x hWitness hz hx hmem
  have h := self_le_apply5 hG N
  have hv' : E.StructuralData (G N) v := ⟨hWitness.1.trans h, hWitness.2.1.trans h, fun l => algOfSize_mono29 h (hWitness.2.2 l)⟩
  have hq : ∀ k, QuotOfSize2 (G (G N)) v (a k) := fun k => hQ E (G N) γ v (a k) hv' (ha k).2 (ha k).1
  choose p q hpq using hq
  exact ⟨a, p, q, rfl, hpq⟩

end SelectionBounds

theorem aeval_cleared_numerator {K : Type} [CommRing K] {γ : Type} {n : ℕ} (v : γ → K) (a : Fin n → K)
    (p q : Fin n → MvPolynomial γ ℤ) (h : ∀ k, aeval v (q k) * a k = aeval v (p k)) (k : Fin n) :
    aeval v (p k * ∏ i ∈ Finset.univ.erase k, q i) = aeval v (∏ i, q i) * a k := by
  rw [map_mul, ← h k, map_prod, map_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ k)]
  ring

theorem bounded_cleared_numerator {γ : Type} {n m : ℕ} (p q : Fin n → MvPolynomial γ ℤ) (hp : ∀ k, Bounded2 m (p k))
    (hq : ∀ k, Bounded2 m (q k)) (k : Fin n) : Bounded2 (m + n * m) (p k * ∏ i ∈ Finset.univ.erase k, q i) :=
  bounded_mono70 (Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Finset.card_erase_le).trans (by simp))) _)
    (bounded_mul19 (hp k) (bounded_prod8 _ _ fun i _ => hq i))

theorem bounded_common_denominator {γ : Type} {n m : ℕ} (q : Fin n → MvPolynomial γ ℤ) (hq : ∀ k, Bounded2 m (q k)) :
    Bounded2 (n * m) (∏ k, q k) := by
  simpa using bounded_prod8 Finset.univ q fun k _ => hq k

end BoundedMonicRelationStatement

open BoundedMonicRelationStatement in
theorem generator_bound_holds : BoundedMonicRelationStatement := by
  intro G G' hL hEstimates g X τ γ ι _ _ _ y c w hS
  obtain ⟨hG, hG'⟩ := hL
  obtain ⟨hMAux8, hR, -, -, hQ, hSp, -, -, -, -, -, hPBound⟩ := hEstimates
  classical
  let E : IndependentParameterField := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have hcard := hS.card_le
  have it : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => iterate_le_iterate7 hG h g
  have h0 : ∀ i, g ≤ G^[i] g := fun i => it (Nat.zero_le i)
  have hCLogT : ∀ i, AlgOfSize2 g y (Sum.elim c X.T i) := by
    rintro (j | i)
    exacts [hS.size.1 j, hS.size.2.2 i]
  have hGraded10 : ∀ N, g ≤ N → E.StructuralData N (Sum.elim c X.T) := fun N h =>
    ⟨by show Fintype.card τ ≤ N; omega, by simp only [Fintype.card_sum, Fintype.card_fin]; omega,
      fun i => algOfSize_mono29 h (hCLogT i)⟩
  obtain ⟨theta2, -, hTheta2, hThetaAlg2, hd, hGenMem4⟩ := hPBound E g (γ ⊕ Fin X.s) ι (Sum.elim c X.T) w (hGraded10 g le_rfl)
    ⟨by show Fintype.card τ ≤ g; omega, by omega, hS.size.2.1⟩ fun l => is_algebraic_over_base_and_basis X c hS.base (w l)
  obtain ⟨d, hdDef⟩ : ∃ d, (minpoly (gen (Sum.elim c X.T)) theta2).natDegree = d := ⟨_, rfl⟩
  rw [hdDef] at hd
  have hBasicBound : d ≤ G^[1] g := hd
  have hThetaSize3 : AlgOfSize2 (G^[1] g) y theta2 := hTheta2
  have hPowNonnegPrime : ∀ k ≤ d, AlgOfSize2 (G^[2] g) y (theta2 ^ k) := fun k hk =>
    algOfSize_pow2 hR E hThetaSize3 (hk.trans hBasicBound)
  have hSpanMem10 : theta2 ^ d ∈ Submodule.span (gen (Sum.elim c X.T)) (Set.range fun k : Fin d => theta2 ^ (k : ℕ)) :=
    mem_span_powers_of_mem_adjoin hThetaAlg2 hdDef.le (pow_mem (IntermediateField.mem_adjoin_simple_self _ theta2) d)
  have h12 : G^[1] g ≤ G^[2] g := it (by norm_num)
  obtain ⟨a, p, q, hsum, hpq⟩ := exists_bounded_span_quotients hG hSp hQ E (N := G^[2] g) (Sum.elim c X.T)
    (fun k : Fin d => theta2 ^ (k : ℕ)) (theta2 ^ d) (hGraded10 _ (h0 2))
    ⟨by show Fintype.card τ ≤ _; have := h0 2; omega, by simp only [Fintype.card_fin]; omega,
      fun k => hPowNonnegPrime k k.2.le⟩ (hPowNonnegPrime d le_rfl) hSpanMem10
  have hp : ∀ k, Bounded2 (G^[4] g) (p k) := fun k => (hpq k).1
  have hq : ∀ k, Bounded2 (G^[4] g) (q k) := fun k => (hpq k).2.1
  have hdm : d ≤ G^[4] g := hBasicBound.trans (it (by norm_num))
  have hIneq2 : G^[4] g + G^[4] g * G^[4] g + G^[4] g * G^[4] g * G^[4] g ≤ G^[5] g :=
    sum_first_three_powers_le_next_iterate hG g le_rfl
  have h1 : d * G^[4] g ≤ G^[4] g * G^[4] g := Nat.mul_le_mul_right _ hdm
  obtain ⟨b, hb⟩ : ∃ b : Fin d → MvPolynomial (γ ⊕ Fin X.s) ℤ,
      ∀ k, b k = p k * (∏ i ∈ Finset.univ.erase k, q i) * (∏ i, q i) ^ (d - 1 - (k : ℕ)) := ⟨_, fun _ => rfl⟩
  have hbSq : ∀ k, Bounded2 (G^[5] g) (b k) := by
    intro k
    rw [hb k]
    refine bounded_mono70 ?_ (bounded_mul19 (bounded_cleared_numerator p q hp hq k) (bounded_pow (bounded_common_denominator q hq) (d - 1 - k)))
    have h2 : (d - 1 - k) * (d * G^[4] g) ≤ G^[4] g * G^[4] g * G^[4] g := by
      calc (d - 1 - k) * (d * G^[4] g) ≤ G^[4] g * (G^[4] g * G^[4] g) := Nat.mul_le_mul (by omega) h1
        _ = _ := by ring
    omega
  obtain ⟨W, hW⟩ : ∃ W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ),
      W = Polynomial.X ^ d - ∑ k : Fin d, Polynomial.C (b k) * Polynomial.X ^ (k : ℕ) := ⟨_, rfl⟩
  have hFrame : UnivariateCoefficientBound (G^[5] g) W := hW ▸ univariate_bound_monic_sub_sum b (hBasicBound.trans (it (by norm_num))) hbSq
  have hTotalDegLe : W.degree = d := by
    rw [hW, Polynomial.degree_sub_eq_left_of_degree_lt] <;> rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_sum_fin_lt b
  have hWMonic3 : W.Monic := hW ▸ Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt b)
  have hQNonneg : evaluationHom2 c X.T (∏ i, q i) ≠ 0 := by
    rw [evalParamsVars_eq_aeval, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun k _ => (hpq k).2.2.1
  obtain ⟨ϑ, hComparisonStep⟩ : ∃ ϑ, ϑ = evaluationHom2 c X.T (∏ i, q i) * theta2 := ⟨_, rfl⟩
  have hδ : AlgOfSize2 (G^[6] g) y (evaluationHom2 c X.T (∏ i, q i)) := by
    rw [evalParamsVars_eq_aeval]
    exact algOfSize_aeval3 hR E (N := G^[5] g) _ (fun i => algOfSize_mono29 (h0 5) (hCLogT i))
      (bounded_mono70 (by omega) (bounded_common_denominator q hq))
  have hVarthetaSize : AlgOfSize2 (G^[7] g) y ϑ := by
    rw [hComparisonStep]
    exact (hMAux8 E (G^[6] g) _ _ hδ (algOfSize_mono29 (it (by norm_num)) hThetaSize3)).2.1
  have hPowBound8 : ∀ k ≤ d, AlgOfSize2 (G^[8] g) y (ϑ ^ k) := fun k hk =>
    algOfSize_pow2 hR E hVarthetaSize (hk.trans (hBasicBound.trans (it (by norm_num))))
  have hThetaIntegral2 : IsIntegral (gen (Sum.elim c X.T)) theta2 := hThetaAlg2.isIntegral
  have hVarthetaAlg : IsAlgebraic (gen (Sum.elim c X.T)) ϑ := is_algebraic_over_base_and_basis X c hS.base ϑ
  have hIntegral50 := hVarthetaAlg.isIntegral
  have hProductAux13 : evalIntoGeneratedField c X.T (∏ i, q i) ≠ 0 := fun h => hQNonneg (by rw [← map_eval_into_generated_field, h, map_zero])
  have hadj : IntermediateField.adjoin (gen (Sum.elim c X.T)) {ϑ} =
      IntermediateField.adjoin (gen (Sum.elim c X.T)) {theta2} := by
    rw [hComparisonStep, ← map_eval_into_generated_field]
    exact adjoin_nonzero_smul_eq_adjoin _ hProductAux13 theta2
  have hdeg : (minpoly (gen (Sum.elim c X.T)) ϑ).natDegree = d := by
    rw [← hdDef, ← IntermediateField.adjoin.finrank hIntegral50, ← IntermediateField.adjoin.finrank hThetaIntegral2, hadj]
  have htop : ∀ x : X.K, x ∈ IntermediateField.adjoin (gen (Sum.elim c X.T)) {ϑ} := by
    intro x
    rw [hadj]
    have hle : gen (Sum.elim c w) ≤
        (IntermediateField.adjoin (gen (Sum.elim c X.T)) {theta2}).restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j | l, rfl⟩
      · exact (IntermediateField.mem_restrictScalars ℚ).2 (IntermediateField.algebraMap_mem _
          (⟨c j, IntermediateField.subset_adjoin ℚ _ ⟨.inl j, rfl⟩⟩ : gen (Sum.elim c X.T)))
      · exact (IntermediateField.mem_restrictScalars ℚ).2 (hGenMem4 l)
    have hx : x ∈ gen (Sum.elim c w) := by
      rw [hS.top]
      exact IntermediateField.mem_top
    exact (IntermediateField.mem_restrictScalars ℚ).1 (hle hx)
  have hWNeZero : evalCoeffPoly c X.T ϑ W = 0 := by
    have hPointwise : ∀ k : Fin d, evaluationHom2 c X.T (b k) * ϑ ^ (k : ℕ) =
        evaluationHom2 c X.T (∏ i, q i) ^ d * (a k * theta2 ^ (k : ℕ)) := by
      intro k
      have hk := k.2
      have hnum : evaluationHom2 c X.T (p k * ∏ i ∈ Finset.univ.erase k, q i) = evaluationHom2 c X.T (∏ i, q i) * a k := by
        rw [evalParamsVars_eq_aeval, evalParamsVars_eq_aeval]
        exact aeval_cleared_numerator _ a p q (fun k => (hpq k).2.2.2) k
      rw [hb k, map_mul (evaluationHom2 c X.T) (p k * ∏ i ∈ Finset.univ.erase k, q i), hnum, map_pow, hComparisonStep, mul_pow]
      calc _ = evaluationHom2 c X.T (∏ i, q i) ^ (1 + (d - 1 - (k : ℕ)) + k) * (a k * theta2 ^ (k : ℕ)) := by ring
        _ = _ := by rw [show 1 + (d - 1 - (k : ℕ)) + k = d by omega]
    rw [hW]
    simp only [evalCoeffPoly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C]
    rw [Finset.sum_congr rfl fun k _ => hPointwise k, ← Finset.mul_sum, ← hsum, hComparisonStep, mul_pow, sub_self]
  have hMapDegree4 : (W.map (evalIntoGeneratedField c X.T)).natDegree = d := by
    rw [hWMonic3.natDegree_map, Polynomial.natDegree_eq_of_degree_eq_some hTotalDegLe]
  have hMapMinpoly : W.map (evalIntoGeneratedField c X.T) = minpoly (gen (Sum.elim c X.T)) ϑ :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hIntegral50) (hWMonic3.map _)
      (minpoly.dvd _ _ (by rw [← evalCoeffPoly_eq_aeval_map]; exact hWNeZero)) (by rw [hMapDegree4, hdeg])
  have h5 : G^[5] g ≤ G' g := (it (by norm_num)).trans (hG' g)
  refine ⟨ϑ, W, algOfSize_mono29 ((it (by norm_num)).trans (hG' g)) hVarthetaSize,
    ⟨hFrame.1.trans h5, fun k => bounded_mono70 h5 (hFrame.2 k)⟩, hWMonic3, hWNeZero, ?_, ?_, ?_⟩
  · rw [evalCoeffPoly_eq_aeval_map, ← Polynomial.derivative_map, hMapMinpoly]
    exact (minpoly.irreducible hIntegral50).separable.aeval_derivative_ne_zero (minpoly.aeval _ _)
  · intro a' ha' ha0 k
    by_contra hNonzero
    have hMapEq12 : a'.map (evalIntoGeneratedField c X.T) ≠ 0 := fun h => hNonzero (by
      rw [← map_eval_into_generated_field, ← Polynomial.coeff_map, h, Polynomial.coeff_zero, map_zero])
    have hle := minpoly.degree_le_of_ne_zero _ ϑ hMapEq12 (by rw [← evalCoeffPoly_eq_aeval_map]; exact ha0)
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hIntegral50), hdeg] at hle
    exact lt_irrefl _ ((hle.trans Polynomial.degree_map_le).trans_lt (ha'.trans_eq hTotalDegLe))
  · intro g' hg' x hx
    have it' : ∀ {i j : ℕ}, i ≤ j → G^[i] g' ≤ G^[j] g' := fun h => iterate_le_iterate7 hG h g'
    have hAtZero : ∀ i, g' ≤ G^[i] g' := fun i => it' (Nat.zero_le i)
    have hgg : ∀ i, G^[i] g ≤ G^[i] g' := fun i => iterate_monotone2 hG i hg'
    have hOcticDiffLt : d ≤ G^[8] g' := hBasicBound.trans ((it (by norm_num)).trans (hgg 8))
    obtain ⟨a₂, p₂, q₂, hSummable4, hRepresentation12⟩ := exists_bounded_span_quotients hG hSp hQ E (N := G^[8] g') (Sum.elim c X.T)
      (fun k : Fin d => ϑ ^ (k : ℕ)) x (hGraded10 _ (hg'.trans (hAtZero 8)))
      ⟨by show Fintype.card τ ≤ _; have := hAtZero 8; omega, by simp only [Fintype.card_fin]; omega,
        fun k => algOfSize_mono29 (hgg 8) (hPowBound8 k k.2.le)⟩ (algOfSize_mono29 (hAtZero 8) hx)
      (mem_span_powers_of_mem_adjoin hVarthetaAlg hdeg.le (htop x))
    have hp₂ : ∀ k, Bounded2 (G^[10] g') (p₂ k) := fun k => (hRepresentation12 k).1
    have hq₂ : ∀ k, Bounded2 (G^[10] g') (q₂ k) := fun k => (hRepresentation12 k).2.1
    have hNatDegreeEq4 : d ≤ G^[10] g' := hOcticDiffLt.trans (it' (by norm_num))
    have hPowerEstimate13 : G^[10] g' + G^[10] g' * G^[10] g' + G^[10] g' * G^[10] g' * G^[10] g' ≤ G^[11] g' :=
      sum_first_three_powers_le_next_iterate hG g' le_rfl
    have hFirst : d * G^[10] g' ≤ G^[10] g' * G^[10] g' := Nat.mul_le_mul_right _ hNatDegreeEq4
    have hEleven : G^[11] g' ≤ G' g' := (it' (by norm_num)).trans (hG' g')
    refine ⟨∏ k, q₂ k, ∑ k : Fin d, Polynomial.C (p₂ k * ∏ i ∈ Finset.univ.erase k, q₂ i) * Polynomial.X ^ (k : ℕ),
      bounded_mono70 (by omega) (bounded_common_denominator q₂ hq₂),
      univariateCoefficientBound_sum_C_mul_X_pow _ (by omega) fun k => bounded_mono70 (by omega) (bounded_cleared_numerator p₂ q₂ hp₂ hq₂ k), ?_, ?_⟩
    · rw [evalParamsVars_eq_aeval, map_prod]
      exact Finset.prod_ne_zero_iff.2 fun k _ => (hRepresentation12 k).2.2.1
    · rw [hSummable4, Finset.mul_sum]
      simp only [evalCoeffPoly, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [evalParamsVars_eq_aeval, evalParamsVars_eq_aeval, aeval_cleared_numerator _ a₂ p₂ q₂ (fun k => (hRepresentation12 k).2.2.2) k]
      ring

end ArithmeticCore.V.Vojta.Field
