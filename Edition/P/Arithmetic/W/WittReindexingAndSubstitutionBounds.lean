/- Reading edition
Combines weighted filtration estimates under injective reindexing, polynomial evaluation
bounds, and coefficient expansions to derive a reduction for Witt polynomial substitution.
-/

import P.Arithmetic.D.DirectionalWittJetReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex evalWittPolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

variable {p : ℕ} [Fact p.Prime]

private def mapCoordIdx {ι ι' : Type} (n : ℕ) (f : ι → ι') (v : CoordIndex fun _ : ι => n) :
    CoordIndex fun _ : ι' => n :=
  ⟨(f v.1.1, v.1.2), v.2⟩

private theorem base_variable_embedding_injective {ι ι' : Type} (n : ℕ) {f : ι → ι'} (hf : Function.Injective f) :
    Function.Injective (mapCoordIdx n f) := by
  rintro ⟨⟨a, j⟩, hj⟩ ⟨⟨b, l⟩, hl⟩ h
  have h' := congrArg Subtype.val h
  simp only [mapCoordIdx, Prod.mk.injEq] at h'
  apply Subtype.ext
  simp only [Prod.mk.injEq]
  exact ⟨hf h'.1, h'.2⟩

omit [Fact p.Prime] in
private theorem indexWeight_mapDomain {ι ι' : Type} (n : ℕ) (f : ι → ι') (a : WittMultiIndex fun _ : ι => n) :
    indexWeight p 1 (Finsupp.mapDomain (mapCoordIdx n f) a) = indexWeight p 1 a := by
  simp only [indexWeight, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  rfl

omit [Fact p.Prime] in
private theorem eval_weight_interval_le_reindex (K : Type) [Field K] (n : ℕ) {κ κ' S : Type} [CommRing S]
    [Algebra K S] (f : κ → κ') (hf : Function.Injective f) (r : CoordinateFamily p κ S) (r' : CoordinateFamily p κ' S)
    (h : ∀ i, r' (f i) = r i) {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    (weightAtLeast p (fun _ : κ => n) K 1 a ⊓ weightAtMost p (fun _ : κ => n) K 1 b).map
        (ev K (fun _ : κ => n) r).toLinearMap ≤
      (weightAtLeast p (fun _ : κ' => n) K 1 a' ⊓ weightAtMost p (fun _ : κ' => n) K 1 b').map
        (ev K (fun _ : κ' => n) r').toLinearMap := by
  classical
  rintro _ ⟨P, hP, rfl⟩
  have hsupp := support_rename_of_injective (f := mapCoordIdx n f) (p := P) (base_variable_embedding_injective n hf)
  obtain ⟨h1, h2⟩ := hP
  refine ⟨rename (mapCoordIdx n f) P, ⟨?_, ?_⟩, ?_⟩
  · simp only [SetLike.mem_coe, weightAtLeast, mem_restrictSupport_iff] at h1 ⊢
    intro d hd
    rw [Finset.mem_coe, hsupp, Finset.mem_image] at hd
    obtain ⟨e, he, rfl⟩ := hd
    have hOneAux3 := h1 he
    simp only [Set.mem_ofPred_eq, indexWeight_mapDomain] at hOneAux3 ⊢
    exact ha.trans hOneAux3
  · simp only [SetLike.mem_coe, weightAtMost, mem_restrictSupport_iff] at h2 ⊢
    intro d hd
    rw [Finset.mem_coe, hsupp, Finset.mem_image] at hd
    obtain ⟨e, he, rfl⟩ := hd
    have hExpBound := h2 he
    simp only [Set.mem_ofPred_eq, indexWeight_mapDomain] at hExpBound ⊢
    exact hExpBound.trans hb
  · simp only [AlgHom.toLinearMap_apply, ev, aeval_rename]
    exact congrArg (fun g => aeval g P) (funext fun v => by simp [mapCoordIdx, h])

section HasPointExpansion
variable {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]

private theorem evaluatedFiltration_mul_le (hSLLe : PeriodRepresentation.weightedSpanLawsStatement) (w : η → WittVector p S) (a b : ℝ) :
    evalSpace p K n w a * evalSpace p K n w b ≤ evalSpace p K n w (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (hSLLe p K n η S w).2.2.1 a b _ _ hy hz

private theorem mul_mem_mul_evaluatedFiltration (hSLLe : PeriodRepresentation.weightedSpanLawsStatement) (w : η → WittVector p S)
    (M : Submodule K S) {a b : ℝ} {y z : S} (hy : y ∈ M * evalSpace p K n w a)
    (hz : z ∈ evalSpace p K n w b) : z * y ∈ M * evalSpace p K n w (a + b) := by
  have h1 : z * y ∈ evalSpace p K n w b * (M * evalSpace p K n w a) := Submodule.mul_mem_mul hz hy
  rw [mul_left_comm] at h1
  have h2 : evalSpace p K n w b * evalSpace p K n w a ≤ evalSpace p K n w (a + b) := by
    rw [add_comm a b]
    exact evaluatedFiltration_mul_le hSLLe w b a
  exact mul_le_mul' le_rfl h2 h1

private theorem mul_evaluated_filtration_mono (hSLLe : PeriodRepresentation.weightedSpanLawsStatement) (w : η → WittVector p S)
    {M M' : Submodule K S} {a b : ℝ} (hM : M ≤ M') (hab : a ≤ b) :
    M * evalSpace p K n w a ≤ M' * evalSpace p K n w b :=
  mul_le_mul' hM ((hSLLe p K n η S w).1 hab)

private theorem weightedSpanBound_mono5 (hSLLe : PeriodRepresentation.weightedSpanLawsStatement) (w : η → WittVector p S) {c c' : ℝ}
    (hc : c ≤ c') {a : WittVector p S} (ha : WittWeightBound p K n w c a) : WittWeightBound p K n w c' a := by
  intro j hj
  refine (hSLLe p K n η S w).1 ?_ (ha j hj)
  gcongr

private theorem weightedSpanBound_map_algebraMap (hSLLe : PeriodRepresentation.weightedSpanLawsStatement) (w : η → WittVector p S) (b : WittVector p K) :
    WittWeightBound p K n w 0 (WittVector.map (algebraMap K S) b) := by
  intro j _
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one, zero_mul, zero_div]
  exact Submodule.smul_mem _ _ (hSLLe p K n η S w).2.1

private theorem weightedSpanBound_pow3 (hSLLe : PeriodRepresentation.weightedSpanLawsStatement) (w : η → WittVector p S) {c : ℕ}
    {a : WittVector p S} (ha : WittWeightBound p K n w c a) (e : ℕ) :
    WittWeightBound p K n w (e * c : ℕ) (a ^ e) := by
  obtain ⟨-, -, -, -, hint, -, hmul, -⟩ := hSLLe p K n η S w
  induction e with
  | zero => simpa using hint 1
  | succ e ih =>
    rw [pow_succ, show (e + 1) * c = e * c + c by ring]
    exact hmul _ _ _ _ ih ha

private theorem witt_span_bound_eval_polynomial (hSLLe : PeriodRepresentation.weightedSpanLawsStatement) (w : η → WittVector p S) {ι : Type}
    {c d : ℕ} (x : ι → WittVector p S) (hx : ∀ l, WittWeightBound p K n w c (x l))
    (f : MvPolynomial ι (WittVector p K)) (hf : f.totalDegree ≤ d) :
    WittWeightBound p K n w (d * c : ℕ) (evalWittPolynomial p K x f) := by
  classical
  obtain ⟨-, -, -, -, hint, hAddRelation, hmul, -⟩ := hSLLe p K n η S w
  have hZeroTerm : WittWeightBound p K n w (d * c : ℕ) 0 :=
    weightedSpanBound_mono5 hSLLe w (by positivity) (by simpa using hint 0)
  rw [evalWittPolynomial, coe_eval₂Hom, eval₂_eq]
  refine Finset.sum_induction _ (WittWeightBound p K n w (d * c : ℕ)) (fun a b ha hb => (hAddRelation _ a b ha hb).1)
    hZeroTerm fun s hs => ?_
  have key : ∀ t : Finset ι, WittWeightBound p K n w ((∑ i ∈ t, s i) * c : ℕ) (∏ i ∈ t, x i ^ s i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hint 1
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, add_mul]
      exact hmul _ _ _ _ (weightedSpanBound_pow3 hSLLe w (hx a) (s a)) ih
  have h1 := hmul 0 _ _ _ (by simpa using weightedSpanBound_map_algebraMap hSLLe w (f.coeff s)) (key s.support)
  refine weightedSpanBound_mono5 hSLLe w ?_ h1
  have hs' : (∑ i ∈ s.support, s i) ≤ d := (le_totalDegree hs).trans hf
  have : (∑ i ∈ s.support, s i) * c ≤ d * c := Nat.mul_le_mul_right c hs'
  exact_mod_cast (by omega : 0 + (∑ i ∈ s.support, s i) * c ≤ d * c)

end HasPointExpansion

omit [Fact p.Prime] in
private theorem totalDegree_pderiv_le8 {σ R : Type} [CommRing R] (P : MvPolynomial σ R) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  exact Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_tsub (fun _ _ _ => Nat.zero_le _)
    |>.trans' (Finset.sum_le_sum fun j _ => by simp)

omit [Fact p.Prime] in
private theorem twice_sum_slot_degree_le_index2 {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : ℕ}
    (hΓ : 2 * m + 2 ≤ Γ) (I : WittMultiIndex fun _ : κ => m + 1) : 2 * ∑ a, slotDegree p I a ≤ index p m Γ I := by
  simp only [slotDegree, index, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hj : v.1.2 < m + 1 := v.2
  have h2 : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := by gcongr

omit [Fact p.Prime] in
private theorem coeff_eval_eq_sum_support {m : ℕ} {ι κ S : Type} [CommRing S]
    (y : CoordinateFamily p ι (CoordPolynomial S fun _ : κ => m + 1)) (P : CoordPolynomial S fun _ : ι => m + 1)
    (I : WittMultiIndex fun _ : κ => m + 1) :
    (ev S (fun _ : ι => m + 1) y P).coeff I =
      ∑ I' ∈ P.support, P.coeff I' * (ev S (fun _ : ι => m + 1) y (monomial I' 1)).coeff I := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun I' _ => ?_
  have h : monomial I' (P.coeff I') = P.coeff I' • monomial I' (1 : S) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, coeff_smul, smul_eq_mul]

private theorem combined_cost_le_tenth_power (c k : ℕ) :
    (c + k + 2) ^ 6 + (k * c + c) * k + (c + k + 2) ^ 4 ≤ (c + k + 2) ^ 10 := by
  set N := c + k + 2 with hN
  have h2 : 2 ≤ N := by omega
  have e1 : (k * c + c) * k ≤ N ^ 6 := by
    have : (k * c + c) * k = (k + 1) * c * k := by ring
    rw [this]
    calc (k + 1) * c * k ≤ N * N * N := by gcongr <;> omega
      _ = N ^ 3 := by ring
      _ ≤ N ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e2 : N ^ 4 ≤ N ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e3 : 3 * N ^ 6 ≤ N ^ 10 := by
    have : 3 ≤ N ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
    calc 3 * N ^ 6 ≤ N ^ 4 * N ^ 6 := Nat.mul_le_mul_right _ this
      _ = N ^ 10 := by ring
  omega

private theorem substitution_index_trichotomy {q θ t k a b u i s : ℕ} (hq : 0 < q) (hTLeK : t ≤ k)
    (hab : a + b ≤ i + s + u)
    (hi : i < (θ + 1) * q) (hs : s + 3 * q ≤ t * q) :
    q ≤ u ∨ (b + q ≤ t * q ∧ a ≤ (θ + k + 1) * q) ∨ a < θ * q := by
  have hk : t * q ≤ k * q := Nat.mul_le_mul_right q hTLeK
  have e1 : (θ + 1) * q = θ * q + q := by ring
  have e2 : (θ + k + 1) * q = θ * q + k * q + q := by ring
  rw [e1] at hi
  rw [e2]
  omega

theorem witt_substitution_bound_reduction : DirectionalSegmentAssembly := by
  intro hSLLe hB hT hS p _ m Γ θ t k c K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x g v A w 𝔅 I hΓ hk hTLeK
    hρ hQ hxv hg affine_height_le_projection_add_const hOrdInjective hI hA
  have hPPowPos : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have hQPos3 : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast hPPowPos
  rw [hT p m Γ θ k ((c + k + 2) ^ 4) K S σ ν κ η ρ Q x g v w I hΓ hk hρ hQ hg hI,
    coeff_eval_eq_sum_support]
  refine Submodule.sum_mem _ fun I' _ => ?_
  have hsub := hS p m Γ θ c k K S σ ν κ η ρ x v A w I' I hΓ hk hρ hxv hI
  obtain ⟨-, -, -, -, hint, hAddRelation, hmul, hSubstEq⟩ := hSLLe p K (m + 1) η S w
  have hτ : ∀ i, WittWeightBound p K (m + 1) w ((k * c + c : ℕ) : ℝ) (derivJacobian p ρ x v A i) := by
    intro i
    unfold derivJacobian
    refine Finset.sum_induction _ (WittWeightBound p K (m + 1) w ((k * c + c : ℕ) : ℝ))
      (fun a b ha hb => (hAddRelation _ a b ha hb).1)
      (weightedSpanBound_mono5 hSLLe w (by positivity) (by simpa using hint 0)) fun l _ => ?_
    exact hmul (k * c) c _ _ (witt_span_bound_eval_polynomial hSLLe w x (fun l => (hxv l).1) _
      ((totalDegree_pderiv_le8 _ _).trans (hρ i.1))) ((hxv l).2 i.2)
  have hWeightEq6 := twice_sum_slot_degree_le_index2 (p := p) hΓ I
  have hsplit := Finset.sum_compl_add_sum A (fun a => slotDegree p I a)
  have hThetaNe2 : (θ + 1) * p ^ m ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  have e1 : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
  have e2 : (θ + k + 1) * p ^ m = θ * p ^ m + k * p ^ m + p ^ m := by ring
  have hDerivedEstimate : ((c + k + 2) ^ 6 : ℕ) + ((k * c + c) * k : ℕ) + ((c + k + 2) ^ 4 : ℕ) ≤
      ((c + k + 2) ^ 10 : ℕ) := combined_cost_le_tenth_power c k
  have hSumBound22 : (((c + k + 2) ^ 6 : ℕ) : ℝ) + ((k * c + c : ℕ) : ℝ) * k +
      (((c + k + 2) ^ 4 : ℕ) : ℝ) ≤ (((c + k + 2) ^ 10 : ℕ) : ℝ) := by exact_mod_cast hDerivedEstimate
  rw [← LinearMap.mulLeft_apply (R := K) (A := S), ← Submodule.mem_comap]
  refine SetLike.le_def.mp (iSup₂_le fun U hU => ?_) hsub
  intro e he
  rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
  obtain ⟨hStepLe2, hScaledSum4⟩ := hU
  have hNondegX2 : U ≤ k * p ^ m := by omega
  have hRatioLe6 : (U : ℝ) / (p : ℝ) ^ m ≤ k := by
    rw [div_le_iff₀ hQPos3]
    exact_mod_cast hNondegX2
  have hMemFiltration : e ∈ evalSpace p K (m + 1) w (((k * c + c : ℕ) : ℝ) * ((U : ℝ) / (p : ℝ) ^ m) +
      (((c + k + 2) ^ 4 : ℕ) : ℝ)) := by
    refine (mul_le_mul' ?_ le_rfl |>.trans (evaluatedFiltration_mul_le hSLLe w _ _)) he
    exact (Submodule.map_mono inf_le_right).trans (hSubstEq _ _ _ _ hτ)
  have hUProp : ((k * c + c : ℕ) : ℝ) * ((U : ℝ) / (p : ℝ) ^ m) ≤ ((k * c + c : ℕ) : ℝ) * k :=
    mul_le_mul_of_nonneg_left hRatioLe6 (by positivity)
  rcases substitution_index_trichotomy hPPowPos hTLeK hStepLe2 hI hA with h1 | ⟨h2, h3⟩ | h3
  ·
    have hIndexLe3 : index p m Γ I' ≤ (θ + k + 1) * p ^ m := by omega
    have hc := hB p m Γ θ c k ((θ + k + 1) * p ^ m) K S σ ν η ρ Q x g w I' hΓ hk hQ
      (fun l => (hxv l).1) hg hIndexLe3
    have heBound2 : e ∈ positiveFilteredSpan p K (m + 1) k (fun i : ν × Option A =>
        i.2.elim (evalWittPolynomial p K x (ρ i.1)) fun a => ∑ l, evalWittPolynomial p K x (pderiv l (ρ i.1)) * v l a) *
        evalSpace p K (m + 1) w (((c + k + 2) ^ 4 : ℕ) : ℝ) := by
      have hinj : Function.Injective (fun i : ν × A => (i.1, (some i.2 : Option A))) := by
        rintro ⟨i, a⟩ ⟨j, b⟩ h
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        rw [h.1, h.2]
      have hOneBound4 : (1 : ℝ) ≤ (U : ℝ) / (p : ℝ) ^ m := by
        rw [le_div_iff₀ hQPos3, one_mul]
        exact_mod_cast h1
      have hle : directionalDerivativeExactSpan p m ρ x v A U ≤ positiveFilteredSpan p K (m + 1) k (fun i : ν × Option A =>
          i.2.elim (evalWittPolynomial p K x (ρ i.1)) fun a =>
            ∑ l, evalWittPolynomial p K x (pderiv l (ρ i.1)) * v l a) := by
        unfold directionalDerivativeExactSpan positiveFilteredSpan
        exact eval_weight_interval_le_reindex K (m + 1) _ hinj (derivJacobian p ρ x v A) _
          (fun i => by simp [derivJacobian]) hOneBound4 hRatioLe6
      exact mul_evaluated_filtration_mono hSLLe w hle le_rfl he
    have := mul_mem_mul_evaluatedFiltration hSLLe w _ heBound2 hc
    refine mul_evaluated_filtration_mono hSLLe w le_sup_right ?_ this
    have h0 : (0 : ℝ) ≤ ((k * c + c : ℕ) : ℝ) * k := by positivity
    linarith
  ·
    have hc := hOrdInjective I' h3 h2
    have := mul_mem_mul_evaluatedFiltration hSLLe w _ hc hMemFiltration
    rw [mul_comm e] at this
    refine mul_evaluated_filtration_mono hSLLe w ?_ ?_ this
    · refine le_trans ?_ le_sup_right
      exact eval_weight_interval_le_reindex K (m + 1) (fun i : ν => (i, (none : Option A)))
        (fun i j h => (Prod.mk.inj h).1) _ _ (fun i => by simp) le_rfl le_rfl
    · linarith
  ·
    have hc := affine_height_le_projection_add_const I' h3
    have := mul_mem_mul_evaluatedFiltration hSLLe w _ hc hMemFiltration
    rw [mul_comm e] at this
    exact mul_evaluated_filtration_mono hSLLe w le_sup_left (by linarith) this

end ArithmeticCore.FixedDegree2
