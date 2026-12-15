/- Reading edition
Proves an index product inequality when adding a finite place, single-place integral
approximation, the scalar local index formula, and invariance under locally unimodular
multiplication.
-/

import P.Arithmetic.S.SuccessiveMinimaAndLocalLatticeIndices

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Matrix

namespace IndexProductBoundOnInsert

variable {F : Type} [Field F] [NumberField F]

theorem finite_place_sum_le_one {α : Type} (v : FinitePlace F) (s : Finset α) (f : α → F)
    (h : ∀ a ∈ s, v (f a) ≤ 1) : v (∑ a ∈ s, f a) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (FinitePlace.add_le v _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))

theorem mulVec_entry_le_one {ι κ : Type} [Fintype κ] (v : FinitePlace F) (A : Matrix ι κ F) (a : κ → F)
    (hA : ∀ i k, v (A i k) ≤ 1) (ha : ∀ k, v (a k) ≤ 1) (l : ι) : v ((A *ᵥ a) l) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine finite_place_sum_le_one v _ _ fun k _ => ?_
  rw [MulHomClass.map_mul v]
  exact (mul_le_mul (hA l k) (ha k) (apply_nonneg v _) zero_le_one).trans_eq (one_mul 1)

theorem finite_place_le_one_of_is_integral13 (v : FinitePlace F) {x : F} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  obtain ⟨y, rfl⟩ : ∃ y : 𝓞 F, (y : F) = x := ⟨⟨x, hx⟩, rfl⟩
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F _ y

theorem is_integral_of_finite_places_le_one3 {x : F} (h : ∀ v : FinitePlace F, v x ≤ 1) : IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 F) F x fun v => by
      have hWitness := h (FinitePlace.mk v)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at hWitness
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).1 (by exact_mod_cast hWitness)
  exact RingOfIntegers.isIntegral_coe y

end IndexProductBoundOnInsert

open scoped Classical in
open IndexProductBoundOnInsert in
theorem index_product_bound_on_insert : IndexProductBoundOnInsert := by
  intro F ι _ _ _ _ n M Φ T w G₁ G₂ G₃ hw hΦ h₁ h₂ h₃ hfin
  have m₁ : ∀ a, a ∈ G₁ ↔ a ∈ restrictedAdmissibleVectors M Φ T := fun a => by rw [← SetLike.mem_coe, h₁]
  have m₂ : ∀ a, a ∈ G₂ ↔ a ∈ restrictedAdmissibleVectors M Φ {w} := fun a => by rw [← SetLike.mem_coe, h₂]
  have m₃ : ∀ a, a ∈ G₃ ↔ a ∈ restrictedAdmissibleVectors M Φ (insert w T) := fun a => by
    rw [← SetLike.mem_coe, h₃]
  have hTNeW : ∀ v ∈ T, v ≠ w := fun v hWitness h => hw (h ▸ hWitness)
  have hPhiW := hΦ w (Finset.mem_insert_self w T)
  have hPhiT : ∀ v ∈ T, ∀ i l, v ((Φ v * M) i l) ≤ 1 := fun v hWitness =>
    hΦ v (Finset.mem_insert_of_mem hWitness)
  have hint : ∀ a ∈ integralVectorSubgroup F n, ∀ (v : FinitePlace F) k, v (a k) ≤ 1 := fun a ha v k =>
    finite_place_le_one_of_is_integral13 v (ha k)
  have hA₁ : integralVectorSubgroup F n ≤ G₁ := fun a ha => (m₁ a).2
    ⟨fun v hWitness l => mulVec_entry_le_one v _ a (hPhiT v hWitness) (hint a ha v) l, fun v _ k => hint a ha v k⟩
  have hA₂ : integralVectorSubgroup F n ≤ G₂ := fun a ha => (m₂ a).2
    ⟨fun v hWitness l => by
      rw [Finset.mem_singleton.1 hWitness]
      exact mulVec_entry_le_one w _ a hPhiW (hint a ha w) l, fun v _ k => hint a ha v k⟩
  have h13 : G₁ ≤ G₃ := fun a ha => by
    obtain ⟨hIn2, hout⟩ := (m₁ a).1 ha
    refine (m₃ a).2 ⟨fun v hWitness l => ?_, fun v hWitness k => hout v (fun h => hWitness
      (Finset.mem_insert_of_mem h)) k⟩
    rcases Finset.mem_insert.1 hWitness with rfl | hWitness
    · exact mulVec_entry_le_one v _ a hPhiW (hout v hw) l
    · exact hIn2 v hWitness l
  have h23 : G₂ ≤ G₃ := fun a ha => by
    obtain ⟨hIn2, hout⟩ := (m₂ a).1 ha
    refine (m₃ a).2 ⟨fun v hWitness l => ?_, fun v hWitness k => hout v (fun h => hWitness
      (Finset.mem_singleton.1 h ▸ Finset.mem_insert_self w T)) k⟩
    rcases Finset.mem_insert.1 hWitness with rfl | hWitness
    · exact hIn2 v (Finset.mem_singleton_self v) l
    · exact mulVec_entry_le_one v _ a (hPhiT v hWitness)
        (hout v fun h => hTNeW v hWitness (Finset.mem_singleton.1 h)) l
  have hinf : G₂ ⊓ G₁ = integralVectorSubgroup F n := by
    refine le_antisymm (fun a ha k => is_integral_of_finite_places_le_one3 fun v => ?_) (le_inf hA₂ hA₁)
    obtain ⟨-, hMemTwo⟩ := (m₂ a).1 ha.1
    obtain ⟨-, hMemOne⟩ := (m₁ a).1 ha.2
    by_cases hWitness : v ∈ T
    · exact hMemTwo v (fun h => hTNeW v hWitness (Finset.mem_singleton.1 h)) k
    · exact hMemOne v hWitness k
  change (integralVectorSubgroup F n).relIndex G₁ * (integralVectorSubgroup F n).relIndex G₂ ≤
    (integralVectorSubgroup F n).relIndex G₃
  have e₁ : (integralVectorSubgroup F n).relIndex G₁ = G₂.relIndex (G₁ ⊔ G₂) := by
    rw [AddSubgroup.relIndex_sup_right, ← AddSubgroup.inf_relIndex_right G₂ G₁, hinf]
  calc (integralVectorSubgroup F n).relIndex G₁ * (integralVectorSubgroup F n).relIndex G₂
      = (integralVectorSubgroup F n).relIndex (G₁ ⊔ G₂) := by
        rw [e₁, mul_comm, AddSubgroup.relIndex_mul_relIndex _ _ _ hA₂ le_sup_right]
    _ ≤ (integralVectorSubgroup F n).relIndex G₃ :=
        AddSubgroup.relIndex_le_of_le_right (sup_le h13 h23) hfin

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

private lemma val_le_one (v : FinitePlace F) (r : 𝓞 F) :
    v (algebraMap (𝓞 F) F r) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one (K := F) (v := FinitePlace.maximalIdeal v) r

private lemma le_one_of_mul_eq_local_denominator (v : FinitePlace F) {z : F} {s t : 𝓞 F}
    (hs : s ∉ (FinitePlace.maximalIdeal v).asIdeal)
    (h : z * algebraMap (𝓞 F) F s = algebraMap (𝓞 F) F t) : v z ≤ 1 := by
  have hs1 : v (algebraMap (𝓞 F) F s) = 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact (FinitePlace.norm_eq_one_iff_notMem (K := F) (v := FinitePlace.maximalIdeal v) s).2 hs
  have ht := val_le_one v t
  rwa [← h, map_mul, hs1, mul_one] at ht

private lemma exists_span_eq_pow_mul_not_le (P : Ideal (𝓞 F)) [P.IsPrime] (hP : P ≠ ⊤) {m : 𝓞 F}
    (hm : m ≠ 0) : ∃ (e : ℕ) (I : Ideal (𝓞 F)), Ideal.span {m} = P ^ e * I ∧ ¬ I ≤ P := by
  have hex : ∃ n, m ∉ P ^ n := by
    by_contra h
    simp only [not_exists, not_not] at h
    have hmem : m ∈ ⨅ n, P ^ n := (Submodule.mem_iInf (fun n : ℕ => P ^ n)).2 h
    rw [Ideal.iInf_pow_eq_bot_of_isDomain P hP] at hmem
    exact hm (Ideal.mem_bot.1 hmem)
  classical
  obtain ⟨e, he⟩ : ∃ e, Nat.find hex = e + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => Nat.find_spec hex ?_
    rw [h0, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top (R := 𝓞 F)
  have hmError : m ∈ P ^ e := by
    have := Nat.find_min hex (show e < Nat.find hex by omega)
    simpa using this
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hmError)
  refine ⟨e, I, hI, fun hle => Nat.find_spec hex ?_⟩
  rw [he, pow_succ]
  have hle' : Ideal.span {m} ≤ P ^ e * P := hI ▸ Ideal.mul_mono_right hle
  exact hle' (Ideal.mem_span_singleton_self m)

theorem single_place_integral_approximation : SinglePlaceIntegralApproximation := by
  intro F _ _ w x
  obtain ⟨y, m, hm0, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hm : m ≠ 0 := nonZeroDivisors.ne_zero hm0
  have hLeading2 : algebraMap (𝓞 F) F m ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).2 hm
  set PowerOfTwoConstraints := FinitePlace.maximalIdeal w with hGeneratedAux
  have hmax : PowerOfTwoConstraints.asIdeal.IsMaximal := PowerOfTwoConstraints.isMaximal
  obtain ⟨e, I, hI, hIP⟩ := exists_span_eq_pow_mul_not_le PowerOfTwoConstraints.asIdeal hmax.ne_top hm
  have hsup : I ⊔ PowerOfTwoConstraints.asIdeal = ⊤ :=
    hmax.out.2 _ (lt_of_le_not_ge le_sup_right fun h => hIP (le_sup_left.trans h))
  have hPermLe : I ⊔ PowerOfTwoConstraints.asIdeal ^ e = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_iff_sup_eq.2 hsup).pow_right)
  obtain ⟨c, hc, p, hp, hcp⟩ :=
    Submodule.mem_sup.1 (show (1 : 𝓞 F) ∈ I ⊔ PowerOfTwoConstraints.asIdeal ^ e by rw [hPermLe]; trivial)
  have hmul : ∀ q ∈ PowerOfTwoConstraints.asIdeal ^ e, ∀ i ∈ I, ∃ t, q * i = t * m := by
    intro q hq i hi
    have hq5 : q * i ∈ Ideal.span {m} := hI ▸ Ideal.mul_mem_mul hq hi
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hq5
    exact ⟨t, ht.symm⟩
  refine ⟨algebraMap (𝓞 F) F c * (algebraMap (𝓞 F) F y / algebraMap (𝓞 F) F m), ?_, ?_⟩
  · obtain ⟨i, hi, hPoint12⟩ := Set.not_subset.1 hIP
    obtain ⟨t, ht⟩ := hmul p hp i hi
    refine le_one_of_mul_eq_local_denominator w (s := i) (t := t * y) hPoint12 ?_
    have hp' : algebraMap (𝓞 F) F p = 1 - algebraMap (𝓞 F) F c := by
      rw [eq_sub_iff_add_eq, ← map_add, add_comm, hcp, map_one]
    have ht' := congrArg (algebraMap (𝓞 F) F) ht
    simp only [map_mul, hp'] at ht'
    rw [map_mul]
    field_simp
    linear_combination (algebraMap (𝓞 F) F y) * ht'
  · intro v hWitness
    have hnle : ¬ PowerOfTwoConstraints.asIdeal ^ e ≤ (FinitePlace.maximalIdeal v).asIdeal := by
      intro hle
      have hle' := Ideal.IsPrime.le_of_pow_le hle
      have heq := hmax.eq_of_le (FinitePlace.maximalIdeal v).isPrime.ne_top hle'
      apply hWitness
      rw [← FinitePlace.maximalIdeal_inj, ← hGeneratedAux]
      exact (HeightOneSpectrum.ext heq).symm
    obtain ⟨q, hq, hqv⟩ := Set.not_subset.1 hnle
    obtain ⟨t, ht⟩ := hmul q hq c hc
    refine le_one_of_mul_eq_local_denominator v (s := q) (t := t * y) hqv ?_
    have ht' := congrArg (algebraMap (𝓞 F) F) ht
    simp only [map_mul] at ht'
    rw [map_mul]
    field_simp
    linear_combination (algebraMap (𝓞 F) F y) * ht'

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField IsDedekindDomain HeightOneSpectrum Matrix

namespace ScalarLocalIndexFormula

variable {F : Type} [Field F] [NumberField F]

theorem finite_place_le_iff_valuation_le4 (w : FinitePlace F) (x y : F) :
    w x ≤ w y ↔ w.maximalIdeal.valuation F x ≤ w.maximalIdeal.valuation F y := by
  rw [← FinitePlace.norm_embedding_eq w x, ← FinitePlace.norm_embedding_eq w y,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_strictMono (one_lt_absNorm_nnreal _)).le_iff_le

theorem finite_place_lt_iff_valuation_lt5 (w : FinitePlace F) (x y : F) :
    w x < w y ↔ w.maximalIdeal.valuation F x < w.maximalIdeal.valuation F y := by
  rw [← FinitePlace.norm_embedding_eq w x, ← FinitePlace.norm_embedding_eq w y,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono (one_lt_absNorm_nnreal _)).lt_iff_lt

theorem finite_place_le_one_iff_valuation_le_one (w : FinitePlace F) (x : F) :
    w x ≤ 1 ↔ w.maximalIdeal.valuation F x ≤ 1 := by
  simpa using finite_place_le_iff_valuation_le4 w x 1

theorem one_le_finite_place_iff_valuation (w : FinitePlace F) (x : F) :
    1 ≤ w x ↔ 1 ≤ w.maximalIdeal.valuation F x := by
  simpa using finite_place_le_iff_valuation_le4 w 1 x

theorem finite_place_integer_le_one9 (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 :=
  (finite_place_le_one_iff_valuation_le_one w _).2 (valuation_le_one (K := F) _ x)

theorem finite_place_le_iff_mem_prime_pow (w : FinitePlace F) (x n : 𝓞 F) (hn : n ≠ 0) :
    w (x : F) ≤ w (n : F) ↔ x ∈ w.maximalIdeal.asIdeal ^
      multiplicity w.maximalIdeal.asIdeal (Ideal.span {n}) := by
  rw [finite_place_le_iff_valuation_le4]
  change w.maximalIdeal.valuation F (algebraMap (𝓞 F) F x) ≤
    w.maximalIdeal.valuation F (algebraMap (𝓞 F) F n) ↔ _
  rw [valuation_of_algebraMap, valuation_of_algebraMap,
    intValuation_eq_exp_neg_multiplicity _ hn, intValuation_le_pow_iff_mem]

theorem mem_local_integral_vectors_one_iff (w : FinitePlace F) (a : Fin 1 → F) :
    a ∈ localIntegralVectors 1 w ↔ w (a 0) ≤ 1 := by
  change (∀ k, w (a k) ≤ 1) ↔ _
  simp [Fin.forall_fin_one]

theorem mem_scalar_integral_preimage_iff (w : FinitePlace F) (d : F) (a : Fin 1 → F) :
    a ∈ localIntegralPreimage w !![d] ↔ w (d * a 0) ≤ 1 := by
  change (∀ k, w ((!![d] *ᵥ a) k) ≤ 1) ↔ _
  simp [Matrix.mulVec, dotProduct]

end ScalarLocalIndexFormula

open ScalarLocalIndexFormula in
theorem scalar_local_index_formula : ScalarLocalIndexFormula := by
  intro F _ _ w d hd hVariance
  set v := w.maximalIdeal
  have hMulAux : v.valuation F d ≤ 1 := (finite_place_le_one_iff_valuation_le_one w d).1 hVariance
  obtain ⟨n, ⟨s, hs⟩, hns⟩ := v.exists_primeCompl_mul_eq_of_integer d hMulAux
  have hs1 : w (s : F) = 1 := by
    have h := (valuation_eq_one_iff_notMem (K := F) (v := v)).2 hs
    exact le_antisymm (finite_place_integer_le_one9 w s) ((one_le_finite_place_iff_valuation w _).2 h.ge)
  have hwn : w (n : F) = w d := by
    change w (algebraMap (𝓞 F) F n) = w d
    rw [← hns, map_mul]
    change w d * w (s : F) = w d
    rw [hs1, mul_one]
  have hnNeZero : n ≠ 0 := by
    rintro rfl
    have : w ((0 : 𝓞 F) : F) = 0 := by simp
    rw [hwn] at this
    exact hd (by simpa using this)
  let g : 𝓞 F →+ localIntegralPreimage w !![d] :=
    { toFun := fun x => ⟨fun _ => (x : F) / d, by
        rw [mem_scalar_integral_preimage_iff, mul_div_cancel₀ _ hd]
        exact finite_place_integer_le_one9 w x⟩
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp [add_div] }
  let H := (localIntegralVectors 1 w).addSubgroupOf (localIntegralPreimage w !![d])
  let Φ : 𝓞 F →+ localIntegralPreimage w !![d] ⧸ H := (QuotientAddGroup.mk' H).comp g
  have hsurj : Function.Surjective Φ := by
    intro q
    induction q using QuotientAddGroup.induction_on with | H a => ?_
    obtain ⟨x, hx⟩ := v.exists_valuation_sub_lt_of_integer (x := d * (a : Fin 1 → F) 0)
      ((finite_place_le_one_iff_valuation_le_one w _).1 ((mem_scalar_integral_preimage_iff w d a).1 a.2))
      (Units.mk0 (v.valuation F d) (by simpa using hd))
    refine ⟨x, ?_⟩
    change (QuotientAddGroup.mk (g x) : localIntegralPreimage w !![d] ⧸ H) = QuotientAddGroup.mk a
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, mem_local_integral_vectors_one_iff]
    have hlt : w ((x : F) - d * (a : Fin 1 → F) 0) < w d :=
      (finite_place_lt_iff_valuation_lt5 w _ _).2 (by simpa using hx)
    have hdPos : 0 < w d := FinitePlace.pos_iff.2 hd
    have heq : -((x : F) / d) + (a : Fin 1 → F) 0 = (d * (a : Fin 1 → F) 0 - x) / d := by
      field_simp; ring
    change w (-((x : F) / d) + (a : Fin 1 → F) 0) ≤ 1
    rw [heq, map_div₀, div_le_one hdPos, map_sub_rev]
    exact hlt.le
  have hKer : Φ.ker = (v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {n})).toAddSubgroup := by
    ext x
    rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, ← finite_place_le_iff_mem_prime_pow w x n hnNeZero, hwn]
    change (QuotientAddGroup.mk (g x) : localIntegralPreimage w !![d] ⧸ H) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, mem_local_integral_vectors_one_iff]
    change w ((x : F) / d) ≤ 1 ↔ _
    rw [map_div₀, div_le_one (FinitePlace.pos_iff.2 hd)]
  have hidx : localPreimageIndex w !![d] =
      Ideal.absNorm (v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {n})) := by
    rw [localPreimageIndex, AddSubgroup.index_eq_card,
      ← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective Φ hsurj).toEquiv, hKer,
      Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rfl
  rw [hidx, map_pow, Nat.cast_pow, ← hwn]
  exact eq_inv_of_mul_eq_one_right (FinitePlace.apply_mul_absNorm_pow_eq_one w hnNeZero)

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Matrix
open scoped Classical

namespace LocalIndexUnimodularInvariance
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def integerRing (w : FinitePlace F) : Subring F where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    change w (a * b) ≤ 1
    rw [map_mul]
    exact (mul_le_mul ha hb (by positivity) zero_le_one).trans_eq (one_mul 1)
  one_mem' := by simp
  add_mem' ha hb := (FinitePlace.add_le w _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' ha := by simpa using ha

def localIntegralMatrix (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F) (hM : ∀ i k, w (M i k) ≤ 1) :
    Matrix (Fin n) (Fin n) (integerRing w) :=
  Matrix.of fun i k => ⟨M i k, hM i k⟩

lemma map_local_integral_matrix (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i k, w (M i k) ≤ 1) : (integerRing w).subtype.mapMatrix (localIntegralMatrix w M hM) = M := by
  ext i k; rfl

lemma adjugate_entry_le_one (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i k, w (M i k) ≤ 1) (i k : Fin n) : w (M.adjugate i k) ≤ 1 := by
  rw [← map_local_integral_matrix w M hM, ← RingHom.map_adjugate]
  exact ((localIntegralMatrix w M hM).adjugate i k).2

lemma chartMatrix_det_ne_zero {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : IsLocallyUnimodular w U) : U.det ≠ 0 := by
  intro h
  have := hU.2
  rw [h, map_zero] at this
  exact zero_ne_one this

lemma unimodular_inv_entry_le_one {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : IsLocallyUnimodular w U) (i k : Fin n) : w (U⁻¹ i k) ≤ 1 := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀,
    hU.2, inv_one, one_mul]
  exact adjugate_entry_le_one w U hU.1 i k

lemma mulVec_mem_local_integral_vectors {w : FinitePlace F} {M : Matrix (Fin n) (Fin n) F}
    (hM : ∀ i k, w (M i k) ≤ 1) {y : Fin n → F} (hy : y ∈ localIntegralVectors n w) :
    M *ᵥ y ∈ localIntegralVectors n w := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact (integerRing w).sum_mem fun j _ => (integerRing w).mul_mem (hM i j) (hy j)

lemma unimodular_mulVec_mem_iff {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : IsLocallyUnimodular w U) {y : Fin n → F} : U *ᵥ y ∈ localIntegralVectors n w ↔ y ∈ localIntegralVectors n w := by
  refine ⟨fun h => ?_, mulVec_mem_local_integral_vectors hU.1⟩
  have := mulVec_mem_local_integral_vectors (unimodular_inv_entry_le_one hU) h
  rwa [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (chartMatrix_det_ne_zero hU)),
    one_mulVec] at this

end LocalIndexUnimodularInvariance

open LocalIndexUnimodularInvariance in
theorem local_index_unimodular_invariance : LocalIndexUnimodularInvariance := by
  intro F _ _ n w U B hU
  have hunit : IsUnit U.det := isUnit_iff_ne_zero.mpr (chartMatrix_det_ne_zero hU)
  constructor
  · have hpre : localIntegralPreimage w (U * B) = localIntegralPreimage w B := by
      ext a
      simp only [localIntegralPreimage, AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe,
        Matrix.mulVecLin_apply, ← mulVec_mulVec]
      exact unimodular_mulVec_mem_iff hU
    show (localIntegralVectors n w).relIndex (localIntegralPreimage w (U * B)) = (localIntegralVectors n w).relIndex (localIntegralPreimage w B)
    rw [hpre]
  · let f : (Fin n → F) →+ (Fin n → F) := (Matrix.mulVecLin U).toAddMonoidHom
    have hf : Function.Surjective f := fun y =>
      ⟨U⁻¹ *ᵥ y, by simp [f, mulVec_mulVec, mul_nonsing_inv _ hunit]⟩
    have hpre : localIntegralPreimage w (B * U) = (localIntegralPreimage w B).comap f := by
      ext a
      simp [localIntegralPreimage, f, mulVec_mulVec]
    have hint : localIntegralVectors n w = (localIntegralVectors n w).comap f := by
      ext a
      simp only [AddSubgroup.mem_comap, f, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply]
      exact (unimodular_mulVec_mem_iff hU).symm
    show (localIntegralVectors n w).relIndex (localIntegralPreimage w (B * U)) = (localIntegralVectors n w).relIndex (localIntegralPreimage w B)
    rw [hpre]
    conv_lhs => rw [hint]
    rw [AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self_of_surjective hf]

end ArithmeticCore.FixedDegree2

end
