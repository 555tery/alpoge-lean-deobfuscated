/- Reading edition
Builds a subring of pairs of two-variable functions with conjugate cyclotomic
q-expansions, and uses it to produce a monic polynomial over j-values whose Galois
conjugates factor over the conjugated approximants.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
public import P.Consequences.N.NormalizedSpecializationAndRootValuations
public import P.Consequences.B.BivariateJPolynomialsForSymmetricSums
public import P.Consequences.J.JInvariantIntegralQExpansion
public import P.Consequences.M.ModularInvariantPolynomialWrappers
public import P.AdditionalResults.Q.QExpansionArithmeticAndUniqueness
import all P.AdditionalResults.B.BivariateQExpansionLevelDescent
import all P.AdditionalResults.B.BivariateQExpansionSymmetricProducts

@[expose] public section

namespace ArithmeticResults.DegreeTheory


open Polynomial UpperHalfPlane
open scoped MatrixGroups
open ModularForm (HasBiQExpansionWithPoles HasQExpansionWithPole)
open Function.Periodic (qParam qParam_ne_zero)

def cyclotomicToSubfield (p : ℕ) [Fact p.Prime] (E : Subfield ℂ) (hE : ∀ x ∈ cyclotomicIntegers p, x ∈ E) :
    cyclotomicIntegers p →+* E where
  toFun x := ⟨x.1, hE x.1 x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

section WeierstrassTheory

attribute [local instance] ModularForm.instHasAntidiagonalProdNat_p

variable {p : ℕ} [Fact p.Prime]

private lemma algebraMap_cyclotomic_apply (x : cyclotomicIntegers p) : algebraMap (cyclotomicIntegers p) ℂ x = x := rfl

private lemma qExpansion_shift {a : ℕ} {c : ℕ → ℕ → cyclotomicIntegers p}
    {f : ℍ → ℍ → ℂ} (h : HasBiQExpansionWithPoles p a a c f) (B : ℕ) :
    HasBiQExpansionWithPoles p (a + B) (a + B)
      (fun i j => if B ≤ i ∧ B ≤ j then c (i - B) (j - B) else 0) f := by
  intro τ σ
  have hg : Function.Injective fun q : ℕ × ℕ => (q.1 + B, q.2 + B) := fun x y hxy => by
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext (by omega) (by omega)
  rw [← hg.hasSum_iff]
  · convert (h τ σ).mul_left (qParam p τ ^ B * qParam p σ ^ B) using 1
    · funext q
      simp only [Function.comp, le_add_iff_nonneg_left, zero_le, and_self, ite_true,
        Nat.add_sub_cancel, pow_add]
      ring
    · ring
  · rintro ⟨i, j⟩ hq
    have : ¬ (B ≤ i ∧ B ≤ j) := fun hij => hq ⟨(i - B, j - B), by simp only [Prod.mk.injEq]; omega⟩
    simp [this]

private lemma qExpansion_const (x : cyclotomicIntegers p) :
    HasBiQExpansionWithPoles p 0 0 (fun m n => if m = 0 ∧ n = 0 then x else 0) fun _ _ => (x : ℂ) := by
  intro τ σ
  convert hasSum_ite_eq ((0, 0) : ℕ × ℕ) (x : ℂ) using 1
  · funext q
    obtain ⟨m, n⟩ := q
    by_cases h : m = 0 ∧ n = 0
    · obtain ⟨rfl, rfl⟩ := h
      simp [algebraMap_cyclotomic_apply]
    · simp [h, Prod.ext_iff]
  · simp

private def conjugateExpansionPairs (σ : cyclotomicIntegers p ≃+* cyclotomicIntegers p) :
    Set ((ℍ → ℍ → ℂ) × (ℍ → ℍ → ℂ)) :=
  {x | ∃ (a : ℕ) (c : ℕ → ℕ → cyclotomicIntegers p), HasBiQExpansionWithPoles p a a c x.1 ∧
    HasBiQExpansionWithPoles p a a (fun m n => σ (c m n)) x.2}

variable (σ : cyclotomicIntegers p ≃+* cyclotomicIntegers p)

private lemma conjugate_expansion_shift {x : (ℍ → ℍ → ℂ) × (ℍ → ℍ → ℂ)} {a : ℕ} {c : ℕ → ℕ → cyclotomicIntegers p}
    (h₁ : HasBiQExpansionWithPoles p a a c x.1)
    (h₂ : HasBiQExpansionWithPoles p a a (fun m n => σ (c m n)) x.2) (B : ℕ) :
    ∃ c' : ℕ → ℕ → cyclotomicIntegers p, HasBiQExpansionWithPoles p (a + B) (a + B) c' x.1 ∧
      HasBiQExpansionWithPoles p (a + B) (a + B) (fun m n => σ (c' m n)) x.2 := by
  refine ⟨_, qExpansion_shift h₁ B, ?_⟩
  convert qExpansion_shift h₂ B using 1
  funext i j
  split_ifs <;> simp

private lemma const_mem_conjugatePairs (x : cyclotomicIntegers p) :
    ((fun _ _ => (x : ℂ)), (fun _ _ => (σ x : ℂ))) ∈ conjugateExpansionPairs σ := by
  refine ⟨0, _, qExpansion_const x, ?_⟩
  convert qExpansion_const (σ x) using 1
  funext m n
  split_ifs <;> simp

private def conjugatePairsSubring : Subring ((ℍ → ℍ → ℂ) × (ℍ → ℍ → ℂ)) where
  carrier := conjugateExpansionPairs σ
  mul_mem' := by
    rintro x y ⟨a, c, hx₁, hx₂⟩ ⟨b, d, hy₁, hy₂⟩
    refine ⟨a + b, fun m n => ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (m, n),
      c q.1.1 q.1.2 * d q.2.1 q.2.2, fun τ σ' => ?_, fun τ σ' => ?_⟩
    · convert ModularForm.hasSum_bivariate_cauchy_product (hx₁ τ σ') (hy₁ τ σ') using 1
      · funext q
        simp only [map_sum, map_mul]
      · simp only [Prod.fst_mul, Pi.mul_apply]
        ring
    · convert ModularForm.hasSum_bivariate_cauchy_product (hx₂ τ σ') (hy₂ τ σ') using 1
      · funext q
        simp only [map_sum, map_mul]
      · simp only [Prod.snd_mul, Pi.mul_apply]
        ring
  one_mem' := by
    convert const_mem_conjugatePairs σ 1 using 1
    ext <;> simp
  add_mem' := by
    rintro x y ⟨a, c, hx₁, hx₂⟩ ⟨b, d, hy₁, hy₂⟩
    obtain ⟨c', hc₁, hc₂⟩ := conjugate_expansion_shift σ hx₁ hx₂ b
    obtain ⟨d', hd₁, hd₂⟩ := conjugate_expansion_shift σ hy₁ hy₂ a
    rw [Nat.add_comm b a] at hd₁ hd₂
    refine ⟨a + b, fun m n => c' m n + d' m n, fun τ σ' => ?_, fun τ σ' => ?_⟩
    · simpa [add_mul, mul_add] using (hc₁ τ σ').add (hd₁ τ σ')
    · simpa [add_mul, mul_add] using (hc₂ τ σ').add (hd₂ τ σ')
  zero_mem' := by
    convert const_mem_conjugatePairs σ 0 using 1
    ext <;> simp
  neg_mem' := by
    rintro x ⟨a, c, hx₁, hx₂⟩
    refine ⟨a, fun m n => -c m n, fun τ σ' => ?_, fun τ σ' => ?_⟩
    · simpa [neg_mul, mul_neg] using (hx₁ τ σ').neg
    · simpa [neg_mul, mul_neg] using (hx₂ τ σ').neg

private lemma conjugate_snd_unique {x y : (ℍ → ℍ → ℂ) × (ℍ → ℍ → ℂ)} (hx : x ∈ conjugateExpansionPairs σ)
    (hy : y ∈ conjugateExpansionPairs σ) (h : x.1 = y.1) : x.2 = y.2 := by
  obtain ⟨a, c, hx₁, hx₂⟩ := hx
  obtain ⟨b, d, hy₁, hy₂⟩ := hy
  obtain ⟨c', hc₁, hc₂⟩ := conjugate_expansion_shift σ hx₁ hx₂ b
  obtain ⟨d', hd₁, hd₂⟩ := conjugate_expansion_shift σ hy₁ hy₂ a
  rw [Nat.add_comm b a] at hd₁ hd₂
  rw [h] at hc₁
  have e : c' = d' := funext₂ fun m n => Subtype.ext (sub_eq_zero.1
    (ModularForm.bivariate_q_coeff_zero_of_hasSum_zero (Fact.out : p.Prime).pos
      (d := fun m n => (c' m n : ℂ) - d' m n)
      (fun τ σ' => by
        have h' := (hc₁ τ σ').sub (hd₁ τ σ')
        rw [sub_self] at h'
        convert h' using 1
        funext q
        simp only [algebraMap_cyclotomic_apply]
        ring) m n))
  subst e
  funext τ σ'
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (qParam_ne_zero _))
    (pow_ne_zero _ (qParam_ne_zero _))) ((hc₂ τ σ').unique (hd₂ τ σ'))

end WeierstrassTheory

section Estimates26

variable {p : ℕ} [Fact p.Prime]

private lemma qExpansion_of_bilinear_sum {r n A : ℕ} (hn : 0 < n)
    {M : Fin r → Fin r → cyclotomicIntegers p} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p}
    (hb : ∀ i, HasShiftedQExpansion2 p A (b i) fun k => β i k) {F : ℍ → ℍ → ℂ}
    (hF : ∀ τ₁ τ₂, n * F τ₁ τ₂ = ∑ i, ∑ i', (M i i' : ℂ) * b i τ₁ * b i' τ₂)
    {g : ℕ → ℕ → cyclotomicIntegers p}
    (hg : ∀ k l, ∑ i, ∑ i', M i i' * β i k * β i' l = n * g k l) :
    HasBiQExpansionWithPoles p A A g F := by
  intro τ₁ τ₂
  have hbSq : ∀ i i', HasSum (fun q : ℕ × ℕ => (M i i' : ℂ) * β i q.1 * β i' q.2 *
      qParam p τ₁ ^ q.1 * qParam p τ₂ ^ q.2)
      ((M i i' : ℂ) * (qParam p τ₁ ^ A * qParam p τ₂ ^ A * (b i τ₁ * b i' τ₂))) := fun i i' => by
    convert (ModularForm.HasBiQExpansionWithPoles.external_product (N := p) (c := β i) (d := β i')
      (fun τ => (hb i).2 τ) (fun τ => (hb i').2 τ) τ₁ τ₂).mul_left (M i i' : ℂ) using 1
    funext q
    simp only [algebraMap_cyclotomic_apply, Subring.coe_mul]
    ring
  have hsum := hasSum_sum (s := Finset.univ) fun i _ =>
    hasSum_sum (s := Finset.univ) fun i' _ => hbSq i i'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [← hasSum_mul_left_iff hn']
  convert hsum using 1
  · funext q
    have hq := congrArg ((↑) : cyclotomicIntegers p → ℂ) (hg q.1 q.2)
    push_cast at hq
    rw [algebraMap_cyclotomic_apply, ← mul_assoc, ← mul_assoc, ← hq]
    simp only [Finset.sum_mul]
  · rw [mul_left_comm, hF]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring

private lemma approx_mem_conjugatePairs {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → cyclotomicIntegers p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ModularExpansionData t N A r b β n m R)
    (σ : cyclotomicIntegers p ≃+* cyclotomicIntegers p) (u : Equiv.Perm (Fin r))
    (hu : ∀ i k, σ (β i k) = β (u i) k) {ψ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det = t)
    (hψ' : ∀ τ₁ τ₂, n * R ψ' τ₁ τ₂ = ∑ i, ∑ i', (σ (m ψ i i') : ℂ) * b (u i) τ₁ * b (u i') τ₂) :
    (R ψ, R ψ') ∈ conjugateExpansionPairs σ := by
  obtain ⟨_, G, -, hG⟩ := hR.cusp_of_orders_11223 ψ ∅ hψ (by simp)
  have hg : ∀ k l, ∑ i, ∑ i', m ψ i i' * β i k * β i' l =
      n * MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 l) G := fun k l => by
    have e₀ : (Finsupp.single 0 k + Finsupp.single 1 l : Fin 2 →₀ ℕ) 0 = k := by simp
    have e₁ : (Finsupp.single 0 k + Finsupp.single 1 l : Fin 2 →₀ ℕ) 1 = l := by simp
    have h := hG (Finsupp.single 0 k + Finsupp.single 1 l)
    rwa [e₀, e₁, Finset.prod_empty, mul_one] at h
  refine ⟨A, _, qExpansion_of_bilinear_sum hR.pos.2 hR.expansion
    (fun τ₁ τ₂ => hR.tensor ψ τ₁ τ₂ hψ) hg,
    qExpansion_of_bilinear_sum (M := fun i i' => σ (m ψ i i')) (b := fun i => b (u i))
      (β := fun i k => β (u i) k) hR.pos.2 (fun i => hR.expansion (u i)) hψ' fun k l => ?_⟩
  have h := congrArg σ (hg k l)
  simpa only [map_sum, map_mul, map_natCast, hu] using h

private lemma exists_int_jInvariant_expansion :
    ∃ e : ℕ → ℤ, HasQExpansionWithPole p p (fun k => ((e k : ℤ) : cyclotomicIntegers p)) modularJ := by
  obtain ⟨c, -, -, hc⟩ := j_integral_expansion
  have hp := (Fact.out : p.Prime).pos
  refine ⟨fun k => if p ∣ k then c (k / p) else 0, fun τ => ?_⟩
  have hg : Function.Injective fun k : ℕ => p * k := fun x y h => Nat.eq_of_mul_eq_mul_left hp h
  rw [← hg.hasSum_iff]
  · convert hc τ using 1
    · funext k
      rw [Function.comp_apply, ModularForm.q_param_one_eq_pow5 hp]
      simp [Nat.mul_div_cancel_left _ hp, pow_mul]
    · rw [ModularForm.q_param_one_eq_pow5 hp, pow_one]
  · rintro k hk
    have : ¬ p ∣ k := fun ⟨l, hl⟩ => hk ⟨l, hl.symm⟩
    simp [this]

private lemma jInvariant_mem_conjugatePairs (σ : cyclotomicIntegers p ≃+* cyclotomicIntegers p) :
    ((fun z₁ _ => modularJ z₁), (fun z₁ _ => modularJ z₁)) ∈ conjugateExpansionPairs σ ∧
      ((fun _ z₂ => modularJ z₂), (fun _ z₂ => modularJ z₂)) ∈ conjugateExpansionPairs σ := by
  obtain ⟨e, he⟩ := exists_int_jInvariant_expansion (p := p)
  have h1 : HasQExpansionWithPole p p
      (fun k => (((if k = p then 1 else 0 : ℤ)) : cyclotomicIntegers p)) fun _ => 1 := by
    intro τ
    convert hasSum_ite_eq p (qParam p τ ^ p) using 1
    · funext k
      split_ifs with h <;> simp [h, algebraMap_cyclotomic_apply]
    · ring
  have h₁ : HasBiQExpansionWithPoles p p p (fun m n => ((e m : ℤ) : cyclotomicIntegers p) *
      ((if n = p then 1 else 0 : ℤ) : cyclotomicIntegers p)) fun z₁ _ => modularJ z₁ := by
    convert ModularForm.HasBiQExpansionWithPoles.external_product he h1 using 1
    funext τ σ'
    rw [mul_one]
  have h₂ : HasBiQExpansionWithPoles p p p (fun m n => ((if m = p then 1 else 0 : ℤ) :
      cyclotomicIntegers p) * ((e n : ℤ) : cyclotomicIntegers p)) fun _ z₂ => modularJ z₂ := by
    convert ModularForm.HasBiQExpansionWithPoles.external_product h1 he using 1
    funext τ σ'
    rw [one_mul]
  exact ⟨⟨p, _, h₁, by simpa only [map_mul, map_intCast] using h₁⟩,
    ⟨p, _, h₂, by simpa only [map_mul, map_intCast] using h₂⟩⟩

private lemma mvPolynomial_eval_mem (σ : cyclotomicIntegers p ≃+* cyclotomicIntegers p)
    (P : MvPolynomial (Fin 2) (cyclotomicIntegers p)) :
    ((fun z₁ z₂ => MvPolynomial.eval₂ (cyclotomicIntegers p).subtype ![modularJ z₁, modularJ z₂] P),
      (fun z₁ z₂ => MvPolynomial.eval₂ ((cyclotomicIntegers p).subtype.comp σ.toRingHom)
        ![modularJ z₁, modularJ z₂] P)) ∈ conjugatePairsSubring σ := by
  obtain ⟨hj₁, hj₂⟩ := jInvariant_mem_conjugatePairs σ
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval₂_C]
    exact const_mem_conjugatePairs σ a
  | add P Q hP hQ =>
    simp only [MvPolynomial.eval₂_add]
    exact add_mem hP hQ
  | mul_X P i hP =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    fin_cases i
    · exact mul_mem hP hj₁
    · exact mul_mem hP hj₂

private lemma map_esymm {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (s : Multiset R) (k : ℕ) : f (s.esymm k) = (s.map f).esymm k := by
  simp [Multiset.esymm, map_multiset_sum, map_multiset_prod, Multiset.powersetCard_map,
    Multiset.map_map]

private lemma conjugate_esymm_eq {t : ZMod p} (R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ)
    (σ : cyclotomicIntegers p ≃+* cyclotomicIntegers p)
    (φ : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p))
    (hφ : ∀ ψ, ψ.det = t → (R ψ, R (φ ψ)) ∈ conjugateExpansionPairs σ) (k : ℕ)
    (P : MvPolynomial (Fin 2) (cyclotomicIntegers p))
    (hP : ∀ z₁ z₂ : ℍ, ((Finset.univ.filter fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) =>
      ψ.det = t).val.map fun ψ => R ψ z₁ z₂).esymm k =
        MvPolynomial.eval₂ (cyclotomicIntegers p).subtype ![modularJ z₁, modularJ z₂] P) (z₁ z₂ : ℍ) :
    MvPolynomial.eval₂ ((cyclotomicIntegers p).subtype.comp σ.toRingHom) ![modularJ z₁, modularJ z₂] P =
      ((Finset.univ.filter fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) =>
        ψ.det = t).val.map fun ψ => R (φ ψ) z₁ z₂).esymm k := by
  set S := Finset.univ.filter fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t
  set x := (S.val.map fun ψ => (R ψ, R (φ ψ))).esymm k with hx
  have hmem : x ∈ conjugatePairsSubring σ := by
    refine Subring.multiset_sum_mem _ _ fun y hy => ?_
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 hy
    refine Subring.multiset_prod_mem _ _ fun z hz => ?_
    obtain ⟨ψ, hψ, rfl⟩ :=
      Multiset.mem_map.1 (Multiset.mem_of_le (Multiset.mem_powersetCard.1 hs).1 hz)
    exact hφ ψ (Finset.mem_filter.1 (Finset.mem_def.2 hψ)).2
  have hRealization : ∀ (w₁ w₂ : ℍ) (π : ((ℍ → ℍ → ℂ) × (ℍ → ℍ → ℂ)) →+* (ℍ → ℍ → ℂ)),
      π x w₁ w₂ = (S.val.map fun ψ => π (R ψ, R (φ ψ)) w₁ w₂).esymm k := fun w₁ w₂ π => by
    have := map_esymm (((Pi.evalRingHom (fun _ : ℍ => ℂ) w₂).comp
      (Pi.evalRingHom (fun _ : ℍ => ℍ → ℂ) w₁)).comp π) (S.val.map fun ψ => (R ψ, R (φ ψ))) k
    rw [Multiset.map_map] at this
    exact this
  have h1 : x.1 = fun z₁ z₂ => MvPolynomial.eval₂ (cyclotomicIntegers p).subtype ![modularJ z₁, modularJ z₂] P := by
    funext w₁ w₂
    rw [← hP]
    exact hRealization w₁ w₂ (RingHom.fst _ _)
  have h2 := congrFun (congrFun (conjugate_snd_unique σ hmem (mvPolynomial_eval_mem σ P) h1) z₁) z₂
  exact h2.symm.trans (hRealization z₁ z₂ (RingHom.snd _ _))

end Estimates26

theorem ModularExpansionData.exists_monic_galois_polynomial {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ModularExpansionData t N A r b β n m R) :
    ∃ Q : Polynomial (MvPolynomial (Fin 2) (cyclotomicIntegers p)), Q.Monic ∧
      (∀ i, (Q.coeff i).degreeOf 0 ≤ (Q.natDegree - i) * A / p ∧
        (Q.coeff i).degreeOf 1 ≤ (Q.natDegree - i) * A / p) ∧
      ∀ σ : cyclotomicIntegers p ≃+* cyclotomicIntegers p,
        ∃ φ : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p),
          (∀ ψ, ψ.det = t → (φ ψ).det = t) ∧ (σ = RingEquiv.refl _ → ∀ ψ, φ ψ = ψ) ∧
          ∀ z₁ z₂ : ℍ, Q.map (MvPolynomial.eval₂Hom ((cyclotomicIntegers p).subtype.comp σ.toRingHom)
              ![modularJ z₁, modularJ z₂]) =
            ∏ ψ ∈ Finset.univ.filter (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t),
              (X - C (R (φ ψ) z₁ z₂)) := by
  classical
  set S := Finset.univ.filter fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t with hS
  set d := S.card with hd
  choose P hP₀ hP₁ hP using hR.esymm_eq_bivariate_j_polynomial exists_bivariate_polynomial_in_j
  set c : Fin d → MvPolynomial (Fin 2) (cyclotomicIntegers p) :=
    fun i => MvPolynomial.C ((-1) ^ (d - (i : ℕ))) * P (d - (i : ℕ)) with hc
  set Q : Polynomial (MvPolynomial (Fin 2) (cyclotomicIntegers p)) :=
    X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ) with hQ
  have hdeg : (∑ i : Fin d, C (c i) * X ^ (i : ℕ)).degree < (d : WithBot ℕ) :=
    degree_sum_fin_lt c
  have hQ2 : Q.Monic := monic_X_pow_add hdeg
  have hQAux : Q.natDegree = d := by
    rw [hQ, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have hcoeff : ∀ k, Q.coeff k = if k = d then 1 else if hk : k < d then c ⟨k, hk⟩ else 0 := by
    intro k
    rw [hQ, coeff_add, coeff_X_pow, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    by_cases hk : k < d
    · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun i _ hi => ite_eq_right fun h => hi (Fin.ext h.symm))
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_right hk.ne, ite_eq_right hk.ne, dite_eq_left hk, ite_eq_left rfl,
        zero_add]
    · rw [Finset.sum_eq_zero fun (i : Fin d) _ => ite_eq_right fun (h : k = (i : ℕ)) => hk (h ▸ i.2),
        dite_eq_right hk, add_zero]
  have key : ∀ σ : cyclotomicIntegers p ≃+* cyclotomicIntegers p,
      ∀ φ : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p),
      (∀ ψ, ψ.det = t → (R ψ, R (φ ψ)) ∈ conjugateExpansionPairs σ) → ∀ z₁ z₂ : ℍ,
        Q.map (MvPolynomial.eval₂Hom ((cyclotomicIntegers p).subtype.comp σ.toRingHom)
          ![modularJ z₁, modularJ z₂]) = ∏ ψ ∈ S, (X - C (R (φ ψ) z₁ z₂)) := by
    intro σ φ hφ z₁ z₂
    have hcard : Multiset.card (S.val.map fun ψ => R (φ ψ) z₁ z₂) = d := by simp [hd]
    rw [Finset.prod_eq_multiset_prod, show (S.val.map fun ψ => X - C (R (φ ψ) z₁ z₂)) =
      (S.val.map fun ψ => R (φ ψ) z₁ z₂).map (fun u => X - C u) by rw [Multiset.map_map]; rfl]
    ext k
    rw [coeff_map, hcoeff]
    by_cases hk : k ≤ d
    · rw [Multiset.prod_X_sub_C_coeff _ (hcard ▸ hk), hcard]
      rcases hk.lt_or_eq with hk | hk
      · rw [ite_eq_right hk.ne, dite_eq_left hk, hc, map_mul, MvPolynomial.eval₂Hom_C,
          MvPolynomial.coe_eval₂Hom, conjugate_esymm_eq R σ φ hφ _ _ (hP _) z₁ z₂]
        simp
        rfl
      · simp [hk, Multiset.esymm, Multiset.powersetCard_zero_left]
    · rw [ite_eq_right (by omega), dite_eq_right (by omega), map_zero, coeff_eq_zero_of_natDegree_lt]
      rw [natDegree_multiset_prod_X_sub_C_eq_card, hcard]
      omega
  refine ⟨Q, hQ2, fun i => ?_, fun σ => ?_⟩
  · rw [hQAux, hcoeff]
    split_ifs with h1 h2
    · constructor <;> (rw [← MvPolynomial.C_1, MvPolynomial.degreeOf_C]; exact Nat.zero_le _)
    · exact ⟨(MvPolynomial.degreeOf_C_mul_le _ _ _).trans (hP₀ _),
        (MvPolynomial.degreeOf_C_mul_le _ _ _).trans (hP₁ _)⟩
    · simp [MvPolynomial.degreeOf_zero]
  by_cases hσ : σ = RingEquiv.refl _
  · subst hσ
    exact ⟨id, fun ψ h => h, fun _ ψ => rfl, key _ id fun ψ hψ => approx_mem_conjugatePairs hR _
      (Equiv.refl _) (fun i k => rfl) hψ fun τ₁ τ₂ => hR.tensor ψ τ₁ τ₂ hψ⟩
  · obtain ⟨u, hu, hSlotAdd⟩ := hR.twist σ
    choose! φ hPhiSpec20 hφ using hSlotAdd
    exact ⟨φ, hPhiSpec20, fun h => absurd h hσ, key σ φ fun ψ hψ =>
      approx_mem_conjugatePairs hR σ u hu hψ (hφ ψ hψ)⟩

end ArithmeticResults.DegreeTheory
