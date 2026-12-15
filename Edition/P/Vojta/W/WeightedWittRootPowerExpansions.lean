/- Reading edition
Establishes weighted span bounds for polynomial evaluations and uses a monic relation to
express powers of a root through lower powers with controlled coefficients.
-/

import P.Vojta.L.LaurentFrameAuxiliaryAndHeightHypotheses
import P.Vojta.W.WittFiltrationAndScaledRootExpansions
import P.Vojta.T.TeichmullerClearingAndRootSummation

section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses.SimpleRootToPowerBasisExpansion
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.WittConstruction
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section ImportedGeneralCase
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem comp_eval_params_vars2 (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (evalParamsVars c x) = evalParamsVars (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [evalParamsVars]
  · intro i; cases i <;> simp [evalParamsVars]

theorem map_evalParamsVars3 (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (evalParamsVars c x f) = evalParamsVars (φ ∘ c) (φ ∘ x) f := by
  rw [← comp_eval_params_vars2]; rfl

theorem map_evalCoeffPoly4 (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (evalCoeffPoly c x Θ a) = evalCoeffPoly (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [evalCoeffPoly, Polynomial.hom_eval₂, comp_eval_params_vars2]

theorem vanishesOnIdeal_comp3 {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : VanishesOnIdeal I c) : VanishesOnIdeal I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]

theorem isPoint_map3 {Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B) (φ : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : IsPoint2 𝓜 c T Θ v) :
    IsPoint2 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← map_evalParamsVars3]; exact h1.map φ, by rw [← map_evalCoeffPoly4, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← map_evalParamsVars3, ← map_evalCoeffPoly4, ← map_mul, h3 f]

theorem mem_of_closure_induction {R σ : Type} [CommRing R] (V : ℕ → Set R)
    (hmono : ∀ a b, a ≤ b → V a ⊆ V b) (hint : ∀ m : ℤ, (m : R) ∈ V 0)
    (hAddRelation : ∀ c x y, x ∈ V c → y ∈ V c → x + y ∈ V c)
    (hmul : ∀ c c' x y, x ∈ V c → y ∈ V c' → x * y ∈ V (c + c'))
    (z : σ → R) (hz : ∀ i, z i ∈ V 1) (f : MvPolynomial σ ℤ) :
    eval₂ (Int.castRingHom R) z f ∈ V f.totalDegree := by
  classical
  have hOneMemZero : (1 : R) ∈ V 0 := by simpa using hint 1
  have hPowMem21 : ∀ (x : R) (e : ℕ), x ∈ V 1 → x ^ e ∈ V e := by
    intro x e hx
    induction e with
    | zero => simpa using hOneMemZero
    | succ e ih => rw [pow_succ]; exact hmul _ _ _ _ ih hx
  have hProdPowMem : ∀ (d : σ →₀ ℕ) (t : Finset σ), ∏ i ∈ t, z i ^ d i ∈ V (∑ i ∈ t, d i) := by
    intro d t
    induction t using Finset.induction_on with
    | empty => simpa using hOneMemZero
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact hmul _ _ _ _ (hPowMem21 _ _ (hz i)) ih
  rw [eval₂_eq]
  have hsum : ∀ t : Finset (σ →₀ ℕ), t ⊆ f.support →
      ∑ d ∈ t, (Int.castRingHom R) (f.coeff d) * ∏ i ∈ d.support, z i ^ d i ∈ V f.totalDegree := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simpa using hmono 0 _ (Nat.zero_le _) (by simpa using hint 0)
    | insert d t hd ih =>
      intro ht
      rw [Finset.sum_insert hd]
      refine hAddRelation _ _ _ ?_ (ih ((Finset.subset_insert _ _).trans ht))
      have h1 := hmul _ _ _ _ (hint (f.coeff d)) (hProdPowMem d d.support)
      refine hmono _ _ ?_ (by simpa using h1)
      exact le_totalDegree (ht (Finset.mem_insert_self d t))
  exact hsum _ subset_rfl

end ImportedGeneralCase

section FrobeniusSpaces
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

omit [CharP K p] in
theorem weighted_span_bound_mono2 {y : η → WittVector p S} {c c' : ℕ} {w : WittVector p S}
    (h : PeriodRepresentation.WittWeightBound p K n y c w) (hc : c ≤ c') : PeriodRepresentation.WittWeightBound p K n y c' w := by
  intro j hj
  refine PeriodRepresentation.eval_space_monotone p K n y ?_ (h j hj)
  have : (c : ℝ) ≤ c' := by exact_mod_cast hc
  gcongr

theorem weight_eval_bounded (y : η → WittVector p S) {γ ι : Type} (c : γ → WittVector p S)
    (x : ι → WittVector p S) (hc : ∀ i, PeriodRepresentation.WittWeightBound p K n y 1 (c i))
    (hx : ∀ i, PeriodRepresentation.WittWeightBound p K n y 1 (x i)) (f : MvPolynomial (γ ⊕ ι) ℤ) {d : ℕ}
    (hf : f.totalDegree ≤ d) : PeriodRepresentation.WittWeightBound p K n y d (evalParamsVars c x f) := by
  obtain ⟨-, -, -, -, hint, hSpanMul, hSpanOne, -⟩ := PeriodRepresentation.weighted_span_laws p K n η S y
  have h := mem_of_closure_induction (fun e : ℕ => {w | PeriodRepresentation.WittWeightBound p K n y e w})
    (fun a b hab w hw => weighted_span_bound_mono2 hw hab) (fun m => by simpa using hint m)
    (fun e a b ha hb => (hSpanMul e a b ha hb).1) (fun e e' a b ha hb => hSpanOne e e' a b ha hb)
    (Sum.elim c x) (fun i => by cases i <;> simp [hc, hx]) f
  exact weighted_span_bound_mono2 h hf

theorem weight_sum_le (y : η → WittVector p S) {ι : Type} (t : Finset ι)
    (f : ι → WittVector p S) {c : ℕ}
    (h : ∀ i ∈ t, PeriodRepresentation.WittWeightBound p K n y c (f i)) : PeriodRepresentation.WittWeightBound p K n y c (∑ i ∈ t, f i) := by
  classical
  obtain ⟨-, -, -, -, hint, hSpanMul, -⟩ := PeriodRepresentation.weighted_span_laws p K n η S y
  induction t using Finset.induction_on with
  | empty => simpa using weighted_span_bound_mono2 (c' := c) (by simpa using hint 0) (Nat.zero_le c)
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (hSpanMul c _ _ (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).1

theorem weight_eval_of_bounded (y : η → WittVector p S) {γ ι : Type} (c : γ → WittVector p S)
    (x : ι → WittVector p S) (hc : ∀ i, PeriodRepresentation.WittWeightBound p K n y 1 (c i))
    (hx : ∀ i, PeriodRepresentation.WittWeightBound p K n y 1 (x i)) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) {g : ℕ}
    (ha : UnivariateCoefficientBound g a) {Θ : WittVector p S} {e : ℕ} (hΘ : PeriodRepresentation.WittWeightBound p K n y e Θ) :
    PeriodRepresentation.WittWeightBound p K n y ((g + g * e : ℕ) : ℝ) (evalCoeffPoly c x Θ a) := by
  obtain ⟨-, -, -, -, hint, -, hSpanOne, -⟩ := PeriodRepresentation.weighted_span_laws p K n η S y
  have hPowMem21 : ∀ k : ℕ, PeriodRepresentation.WittWeightBound p K n y ((e * k : ℕ) : ℝ) (Θ ^ k) := by
    intro k
    induction k with
    | zero =>
      have h := hint 1
      rw [Int.cast_one] at h
      rw [pow_zero, Nat.mul_zero, Nat.cast_zero]
      exact h
    | succ k ih =>
      have h := hSpanOne _ _ _ _ ih hΘ
      rw [← Nat.mul_succ, ← pow_succ] at h
      exact h
  have h2 : evalCoeffPoly c x Θ a = ∑ k ∈ Finset.range (a.natDegree + 1),
      evalParamsVars c x (a.coeff k) * Θ ^ k :=
    Polynomial.eval₂_eq_sum_range _ _
  rw [h2]
  refine weight_sum_le y _ _ fun k hk => ?_
  have hk' : k ≤ g := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans ha.1
  have h3 := hSpanOne _ _ _ _ (weight_eval_bounded y c x hc hx _ (ha.2 k).1) (hPowMem21 k)
  refine weighted_span_bound_mono2 h3 ?_
  exact Nat.add_le_add_left (by rw [Nat.mul_comm g e]; exact Nat.mul_le_mul_left e hk') g

omit [CharP K p] in
theorem weighted_span_bound_teichmuller_coeff_zero2 {y : η → WittVector p S} {c : ℕ} {w : WittVector p S}
    (h : PeriodRepresentation.WittWeightBound p K n y c w) : PeriodRepresentation.WittWeightBound p K n y c
        (WittVector.teichmuller p (w.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · rw [WittVector.teichmuller_coeff_zero]; exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos p _ j hpos]; exact Submodule.zero_mem _

omit [CharP K p] in
theorem algebraMap_forward (y : η → WittVector p S) (w : WittVector p K) (c : ℕ) :
    PeriodRepresentation.WittWeightBound p K n y c (WittVector.map (algebraMap K S) w) := by
  intro j hj
  rw [WittVector.map_coeff]
  refine PeriodRepresentation.eval_space_monotone p K n y ?_ (PeriodRepresentation.algebraMap_mem_filtration p K n y _)
  positivity

end FrobeniusSpaces

section Reduction
variable {p : ℕ} {K : Type} [Field K] {n s : ℕ} {S : Type} [CommRing S] [Algebra K S]

def weightedEvalSpace (K : Type) [Field K] (n : ℕ) {S : Type} [CommRing S] [Algebra K S] (T : CoordinateFamily p (Fin s) S)
    (θ : S) (N : ℕ) (r : ℝ) : Set S :=
  {z | ∃ A : Fin N → CoordPolynomial K (fun _ : Fin s => n), (∀ j, A j ∈ weightAtMost p _ K 1 r) ∧
    z = ∑ j, ev K _ T (A j) * θ ^ (j : ℕ)}

variable {T : CoordinateFamily p (Fin s) S} {θ : S} {N : ℕ}

theorem C_mem_weight_at_most [Fact p.Prime] {ι : Type} {dep : ι → ℕ} (k : K) {r : ℝ} (hr : 0 ≤ r) :
    (C k : CoordPolynomial K dep) ∈ weightAtMost p dep K 1 r := by
  classical
  refine mem_weightAtMost_iff.2 fun d hd => ?_
  rw [mem_support_iff, coeff_C] at hd
  split_ifs at hd with h
  · subst h
    simpa [indexWeight] using hr
  · exact absurd rfl hd

theorem filtered_space_mono [Fact p.Prime] {r r' : ℝ} (h : r ≤ r') {z : S} (hz : z ∈ weightedEvalSpace K n T θ N r) :
    z ∈ weightedEvalSpace K n T θ N r' := by
  obtain ⟨A, hA, rfl⟩ := hz
  exact ⟨A, fun j => mem_weightAtMost_iff.2 fun d hd => (mem_weightAtMost_iff.1 (hA j) d hd).trans h, rfl⟩

theorem zero_mem_filtered_space (r : ℝ) : (0 : S) ∈ weightedEvalSpace K n T θ N r :=
  ⟨0, fun _ => Submodule.zero_mem _, by simp⟩

theorem add_mem_filtered_space {r : ℝ} {z z' : S} (hz : z ∈ weightedEvalSpace K n T θ N r)
    (hz' : z' ∈ weightedEvalSpace K n T θ N r) :
    z + z' ∈ weightedEvalSpace K n T θ N r := by
  obtain ⟨A, hA, rfl⟩ := hz
  obtain ⟨A', hA', rfl⟩ := hz'
  refine ⟨A + A', fun j => Submodule.add_mem _ (hA j) (hA' j), ?_⟩
  simp [add_mul, Finset.sum_add_distrib]

theorem smul_mem_ballSpace {r : ℝ} (k : K) {z : S} (hz : z ∈ weightedEvalSpace K n T θ N r) :
    k • z ∈ weightedEvalSpace K n T θ N r := by
  obtain ⟨A, hA, rfl⟩ := hz
  refine ⟨k • A, fun j => Submodule.smul_mem _ k (hA j), ?_⟩
  simp [Finset.smul_sum]

theorem sum_mem_filtered_space {r : ℝ} {ι : Type} (t : Finset ι) (f : ι → S)
    (h : ∀ i ∈ t, f i ∈ weightedEvalSpace K n T θ N r) :
    ∑ i ∈ t, f i ∈ weightedEvalSpace K n T θ N r := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero_mem_filtered_space r
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact add_mem_filtered_space (h i (Finset.mem_insert_self i t))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem eval_mem_of_weight_bound [Fact p.Prime] {r d : ℝ} {Q : CoordPolynomial K (fun _ : Fin s => n)}
    (hQ : Q ∈ weightAtMost p _ K 1 d) {z : S}
    (hz : z ∈ weightedEvalSpace K n T θ N r) :
    ev K _ T Q * z ∈ weightedEvalSpace K n T θ N (d + r) := by
  obtain ⟨A, hA, rfl⟩ := hz
  refine ⟨fun j => Q * A j, fun j => mul_mem_weightAtMost hQ (hA j), ?_⟩
  simp [Finset.mul_sum, mul_assoc]

theorem pow_mem_ballSpace [Fact p.Prime] {j : ℕ} (hj : j < N) :
    θ ^ j ∈ weightedEvalSpace K n T θ N 0 := by
  classical
  refine ⟨fun i => if i = ⟨j, hj⟩ then 1 else 0, fun i => ?_, ?_⟩
  · by_cases hi : i = ⟨j, hj⟩
    · simpa [hi] using C_mem_weight_at_most (p := p) (dep := fun _ : Fin s => n) (1 : K) le_rfl
    · simp only [hi, ↓reduceIte]; exact Submodule.zero_mem _
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun i _ hi => by simp [hi]) (by simp)]
    simp

theorem witt_family_weight_bound [Fact p.Prime] {w : ℝ} (hw : 0 ≤ w) (ω : Fin N → CoordPolynomial K (fun _ : Fin s => n))
    (hω : ∀ k, ω k ∈ weightAtMost p _ K 1 w) (hθ : θ ^ N = -∑ k : Fin N, ev K _ T (ω k) * θ ^ (k : ℕ))
    (e : ℕ) :
    θ ^ e ∈ weightedEvalSpace K n T θ N (e * w) := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    by_cases he : e < N
    · exact filtered_space_mono (by positivity) (pow_mem_ballSpace he)
    obtain ⟨m, rfl⟩ : ∃ m, e = N + m := ⟨e - N, by omega⟩
    rw [pow_add, hθ, neg_mul, Finset.sum_mul]
    have hneg : ∀ z : S, z ∈ weightedEvalSpace K n T θ N ((N + m : ℕ) * w) →
        -z ∈ weightedEvalSpace K n T θ N ((N + m : ℕ) * w) := fun z hz => by
      simpa using smul_mem_ballSpace (-1 : K) hz
    refine hneg _ (sum_mem_filtered_space _ _ fun k _ => ?_)
    rw [mul_assoc, ← pow_add]
    have h1 := eval_mem_of_weight_bound (hω k) (ih (k + m) (by omega))
    refine filtered_space_mono ?_ h1
    have hk : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.2
    push_cast
    nlinarith

theorem exists_witt_relation [Fact p.Prime] {g : ℕ} (ω : Fin N → CoordPolynomial K (fun _ : Fin s => n))
    (hω : ∀ k, ω k ∈ weightAtMost p _ K 1 (g * ((p : ℝ) / p ^ n)))
    (hθ : θ ^ N = -∑ k : Fin N, ev K _ T (ω k) * θ ^ (k : ℕ)) {r : ℝ} {z : S}
    (hz : z ∈ PeriodRepresentation.evalSpace p K n (fun o : Option (Fin s) =>
        o.elim (WittVector.teichmuller p θ) T) r) :
    z ∈ weightedEvalSpace K n T θ N ((g + 1) * r) := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hz
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
  rw [AlgHom.toLinearMap_apply, ← Q.support_sum_monomial_coeff, map_sum]
  refine sum_mem_filtered_space _ _ fun a ha => ?_
  have hIndexWeightLeR : indexWeight p 1 a ≤ r := (mem_weightAtMost_iff.1 hQ) a ha
  rw [show monomial a (Q.coeff a) = Q.coeff a • monomial a
      (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul]
  refine smul_mem_ballSpace _ ?_
  rcases PeriodRepresentation.ev_teichmuller_monomial p K n T θ a with h | ⟨m, b, h, hd⟩
  · rw [h]; exact zero_mem_filtered_space _
  have hb : 0 ≤ indexWeight p 1 b := indexWeight_nonneg (fun _ => zero_le_one) b
  have hScaledMNonneg : 0 ≤ (m : ℝ) * ((p : ℝ) / p ^ n) := mul_nonneg (Nat.cast_nonneg m) hq
  have hMonomialWeight : monomial b (1 : K) ∈ weightAtMost p (fun _ : Fin s => n) K 1 (indexWeight p 1 b) :=
      mem_weightAtMost_iff.2 fun a' ha' => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha')]
  rw [h, mul_comm (θ ^ m)]
  have h1 := eval_mem_of_weight_bound hMonomialWeight (witt_family_weight_bound (mul_nonneg (Nat.cast_nonneg g) hq) ω hω hθ m)
  refine filtered_space_mono ?_ h1
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have e1 : (m : ℝ) * (g * ((p : ℝ) / p ^ n)) = g * (m * ((p : ℝ) / p ^ n)) := by ring
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left (show (m : ℝ) * ((p : ℝ) / p ^ n) ≤ r by linarith) hg]

end Reduction

end ArithmeticCore.V.FourPointHypotheses.SimpleRootToPowerBasisExpansion
