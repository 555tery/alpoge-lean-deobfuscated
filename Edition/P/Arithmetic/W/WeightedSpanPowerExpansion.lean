/- Reading edition
Uses zeroth Witt coordinate formulas and multiplication of weighted spans to derive an
expansion for powers with bounded exponents modulo relations.
-/

import P.Arithmetic.E.ExplicitAbcWittFormDefinitions

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat.ExplicitAbc
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

namespace PowerExpansionFromWeightedSpan

variable {p : ℕ} [Fact p.Prime] {ι : Type}

def zerothCoordIndex (l : ι) : CoordIndex (fun _ : ι => 2) := ⟨(l, 0), by norm_num⟩

theorem zeroth_coord_index_injective : Function.Injective (zerothCoordIndex : ι → CoordIndex (fun _ : ι => 2)) := fun l l' h => by
  simpa [zerothCoordIndex] using congrArg (fun v : CoordIndex (fun _ : ι => 2) => v.1.1) h

theorem int_mv_polynomial_ring_hom_ext {R : Type} [CommRing R] {f g : MvPolynomial ι ℤ →+* R} (h : ∀ l, f (X l) = g (X l)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun c => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) c) h

theorem weight_at_most_mono16 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    weightAtMost p (fun _ : ι => 2) (PrimeFieldClosure p) ω γ ≤ weightAtMost p (fun _ : ι => 2) (PrimeFieldClosure p) ω γ' :=
  fun _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

theorem one_mem_weight_at_most_of_nonneg3 {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : CombinationSystem p 2 ι) ∈
    weightAtMost p _ (PrimeFieldClosure p) ω γ := by
  classical
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  have ha0 : a = 0 := by
    by_contra h'
    exact (mem_support_iff.1 ha) (by simp [coeff_one, Ne.symm h'])
  subst ha0
  simpa [indexWeight] using h

theorem prod_mem_weight_at_most_sum6 {σ : Type} (S : Finset σ) {ω : ι → ℝ} (f : σ → CombinationSystem p 2 ι) (c : σ → ℝ)
    (h : ∀ s ∈ S, f s ∈ weightAtMost p _ (PrimeFieldClosure p) ω (c s)) : ∏ s ∈ S, f s ∈ weightAtMost p _
        (PrimeFieldClosure p) ω (∑ s ∈ S, c s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_mem_weight_at_most_of_nonneg3 (p := p) (ω := ω) le_rfl
  | insert s S hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs]
    exact mul_mem_weightAtMost (h s (Finset.mem_insert_self s S)) (ih fun t ht => h t (Finset.mem_insert_of_mem ht))

theorem symbol_coeff_zero_eq_rename_map (g : MvPolynomial ι ℤ) :
    (symbol p 2 g).coeff 0 = rename zerothCoordIndex (map (Int.castRingHom (PrimeFieldClosure p)) g) := by
  have h : (WittVector.constantCoeff (p := p) (R := CombinationSystem p 2 ι)).comp
      (eval₂Hom (Int.castRingHom _) (wittVariables p (fun _ : ι => 2) (PrimeFieldClosure p))) =
      (rename zerothCoordIndex : MvPolynomial ι (PrimeFieldClosure p) →ₐ[PrimeFieldClosure p] CombinationSystem
          p 2 ι).toRingHom.comp (map (Int.castRingHom (PrimeFieldClosure p))) :=
    int_mv_polynomial_ring_hom_ext fun l => by simp [wittVariables, zerothCoordIndex, WittVector.constantCoeff_apply]
  have := RingHom.congr_fun h g
  simp only [RingHom.coe_comp, Function.comp_apply, coe_eval₂Hom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    WittVector.constantCoeff_apply] at this
  exact this

theorem symbol_coeff_zero_pow_eq_lift (g : MvPolynomial ι ℤ) : (symbol p 2 g).coeff 0 ^ p = frobeniusSymbol p 2 g := by
  have : CharP (CombinationSystem p 2 ι) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ (PrimeFieldClosure p)) p
  have h : (frobenius (CombinationSystem p 2 ι) p).comp
      ((rename zerothCoordIndex : MvPolynomial ι (PrimeFieldClosure p) →ₐ[PrimeFieldClosure p] CombinationSystem
          p 2 ι).toRingHom.comp (map (Int.castRingHom (PrimeFieldClosure p)))) =
      (wittFrobeniusSubstitution p (fun _ : ι => 2) (PrimeFieldClosure p)).toRingHom.comp (map (Int.castRingHom (PrimeFieldClosure p))) :=
    int_mv_polynomial_ring_hom_ext fun l => by simp [wittFrobeniusSubstitution, wittVariables, zerothCoordIndex, frobenius_def]
  rw [symbol_coeff_zero_eq_rename_map]
  simpa [frobenius_def, frobeniusSymbol] using RingHom.congr_fun h g

theorem index_weight_zeroth_map_domain (ω : ι → ℝ) (d : ι →₀ ℕ) :
    indexWeight p ω (Finsupp.mapDomain zerothCoordIndex d) = (d.sum fun l n => (n : ℝ) * ω l) / p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [indexWeight, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  simp only [coordWeight, zerothCoordIndex, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp
  ring

theorem symbol_coeff_zero_mem_of_weight_le (ω : ι → ℝ) (g : MvPolynomial ι ℤ) (c : ℝ)
    (h : ∀ d ∈ g.support, (d.sum fun l n => (n : ℝ) * ω l) ≤ c) :
    (symbol p 2 g).coeff 0 ∈ weightAtMost p _ (PrimeFieldClosure p) ω (c / p) := by
  classical
  rw [symbol_coeff_zero_eq_rename_map]
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [support_rename_of_injective zeroth_coord_index_injective] at ha
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 ha
  rw [index_weight_zeroth_map_domain]
  exact div_le_div_of_nonneg_right (h d (support_map_subset _ _ hd)) (Nat.cast_nonneg p)

theorem symbol_coeff_zero_mem_of_degree_le_two (g : MvPolynomial ι ℤ) (hg : g.totalDegree ≤ 2) :
    (symbol p 2 g).coeff 0 ∈ weightAtMost p _ (PrimeFieldClosure p) 1 (2 / p) := by
  refine symbol_coeff_zero_mem_of_weight_le 1 g 2 fun d hd => ?_
  have h := (le_totalDegree hd).trans hg
  have : ((d.sum fun _ e => e : ℕ) : ℝ) ≤ 2 := by exact_mod_cast h
  simpa [Finsupp.sum] using this

theorem symbol_coeff_zero_mem_of_homogeneous (w : ι → ℕ) (g : MvPolynomial ι ℤ) (m : ℕ)
    (hg : g.IsWeightedHomogeneous w m) :
    (symbol p 2 g).coeff 0 ∈ weightAtMost p _ (PrimeFieldClosure p) (fun l => (w l : ℝ)) (m / p) := by
  refine symbol_coeff_zero_mem_of_weight_le _ g m fun d hd => le_of_eq ?_
  have h := hg (mem_support_iff.1 hd)
  rw [Finsupp.weight_apply] at h
  rw [← h]
  simp [Finsupp.sum]


section HasPointExpansion
variable (p) {σ 𝒲 κ : Type} [Fintype σ] (w : ι → ℕ) (g : σ → MvPolynomial ι ℤ) (m : σ → ℕ) (o : 𝒲 → σ → ℝ)
  (D : ℕ) (E : ℝ) (V : 𝒲 → ℝ)

def scaledProductSpan (t : ℕ) : Submodule (PrimeFieldClosure p) (CombinationSystem p 2 ι) :=
  ⨆ (a : σ → ℕ) (_ : ∑ s, a s ≤ t * (p * D)) (_ : ∀ v, (t : ℝ) * (V v * p) ≤ ∑ s, a s * o v s),
    Submodule.span (PrimeFieldClosure p) {∏ s, (symbol p 2 (g s)).coeff 0 ^ a s} *
      (weightAtMost p _ _ 1 (t * D) ⊓ weightAtMost p _ _ (fun l => (w l : ℝ)) (t * E - (∑ s, a s * m s : ℕ) / p))

def weightedRelationSpace (ρ : κ → MvPolynomial ι ℤ) (c : ℝ) : Submodule (PrimeFieldClosure p) (CombinationSystem p 2 ι) :=
  relationSpace p (PrimeFieldClosure p) 2 D (fun i => symbol p 2 (ρ i)) * weightAtMost p _ _ 1 c
end HasPointExpansion

variable {σ 𝒲 κ : Type} [Fintype σ] {w : ι → ℕ} {g : σ → MvPolynomial ι ℤ} {m : σ → ℕ} {o : 𝒲 → σ → ℝ}
  {D : ℕ} {E : ℝ} {V : 𝒲 → ℝ}

theorem product_span_le_scaled_span_one : weightedProductSpan p w g m o D E V ≤ scaledProductSpan p w g m o D E V 1 := by
  refine iSup_le fun a => iSup_le fun h₁ => iSup_le fun h₂ => ?_
  refine le_iSup_of_le a (le_iSup_of_le (by simpa using h₁) (le_iSup_of_le (fun v => by simpa using h₂ v) ?_))
  simp

theorem one_mem_scaled_span_zero : (1 : CombinationSystem p 2 ι) ∈ scaledProductSpan p w g m o D E V 0 := by
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simp)
    (Submodule.mem_iSup_of_mem (fun v => by simp) ?_))
  exact Submodule.mem_span_singleton_mul.2
    ⟨1, Submodule.mem_inf.2 ⟨one_mem_weight_at_most_of_nonneg3 (by simp), one_mem_weight_at_most_of_nonneg3 (by simp)⟩, by simp⟩

theorem scaled_span_mul_le (i j : ℕ) :
    scaledProductSpan p w g m o D E V i * scaledProductSpan p w g m o D E V j ≤ scaledProductSpan p w g m o D E V (i + j) := by
  simp only [scaledProductSpan, Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff]
  intro b hb₁ hb₂ a ha₁ ha₂
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_span_singleton_mul.1 hx
  obtain ⟨q', hq', rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  obtain ⟨hq₁, hq₂⟩ := Submodule.mem_inf.1 hq
  obtain ⟨hWeightBound2, hWeight⟩ := Submodule.mem_inf.1 hq'
  refine Submodule.mem_iSup_of_mem (a + b) (Submodule.mem_iSup_of_mem ?_ (Submodule.mem_iSup_of_mem ?_ ?_))
  · simp only [Pi.add_apply, Finset.sum_add_distrib]
    calc _ ≤ i * (p * D) + j * (p * D) := add_le_add ha₁ hb₁
      _ = (i + j) * (p * D) := by ring
  · intro v
    have h₁ := ha₂ v
    have h₂ := hb₂ v
    simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    linarith
  · refine Submodule.mem_span_singleton_mul.2 ⟨q * q', Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
    · exact weight_at_most_mono16 (le_of_eq (by push_cast; ring)) (mul_mem_weightAtMost hq₁ hWeightBound2)
    · refine weight_at_most_mono16 (le_of_eq ?_) (mul_mem_weightAtMost hq₂ hWeight)
      simp only [Pi.add_apply, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, add_mul, Finset.sum_add_distrib]
      ring
    · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      ring

theorem scaled_span_le_weight_at_most (hg : ∀ s, (g s).totalDegree ≤ 2) (t : ℕ) :
    scaledProductSpan p w g m o D E V t ≤ weightAtMost p _ (PrimeFieldClosure p) 1 (3 * t * D) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine iSup_le fun a => iSup_le fun h₁ => iSup_le fun _ => fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_span_singleton_mul.1 hx
  have hG := prod_mem_weight_at_most_sum6 (p := p) Finset.univ (ω := 1) (fun s => (symbol p 2 (g s)).coeff 0 ^ a s)
    (fun s => a s * (2 / p)) fun s _ => pow_mem_weight_le (symbol_coeff_zero_mem_of_degree_le_two (g s) (hg s)) (a s)
  refine weight_at_most_mono16 ?_ (mul_mem_weightAtMost hG (Submodule.mem_inf.1 hq).1)
  have h₁' : (∑ s, (a s : ℝ)) ≤ t * (p * D) := by exact_mod_cast h₁
  rw [← Finset.sum_mul]
  have h₂ : (∑ s, (a s : ℝ)) * (2 / p) ≤ 2 * t * D :=
    calc (∑ s, (a s : ℝ)) * (2 / p) ≤ (t * (p * D)) * (2 / p) := mul_le_mul_of_nonneg_right h₁' (by positivity)
      _ = 2 * t * D := by field_simp
  have h₃ : (0 : ℝ) ≤ t * D := by positivity
  linarith

theorem mul_mem_weighted_relation_space {ρ : κ → MvPolynomial ι ℤ} {c d : ℝ} {r q : CombinationSystem p 2 ι}
    (hr : r ∈ weightedRelationSpace p D ρ c)
    (hq : q ∈ weightAtMost p _ (PrimeFieldClosure p) 1 d) : r * q ∈ weightedRelationSpace p D ρ (c + d) := by
  have : weightedRelationSpace p D ρ c * weightAtMost p _ (PrimeFieldClosure p) 1 d ≤ weightedRelationSpace p D ρ (c + d) := by
    rw [weightedRelationSpace, mul_assoc]
    exact mul_le_mul' le_rfl (Submodule.mul_le.2 fun x hx y hy => mul_mem_weightAtMost hx hy)
  exact this (Submodule.mul_mem_mul hr hq)

theorem weighted_relation_space_mono {ρ : κ → MvPolynomial ι ℤ} {c c' : ℝ} (h : c ≤ c') :
    weightedRelationSpace p D ρ c ≤ weightedRelationSpace p D ρ c' :=
  mul_le_mul' le_rfl (weight_at_most_mono16 h)

theorem weighted_relation_space_le_relations {ρ : κ → MvPolynomial ι ℤ} {k : ℕ} (hk : D ≤ k) {c : ℝ} (hc : c ≤ k) :
    weightedRelationSpace p D ρ c ≤ truncatedRelationSpace p 2 k ρ :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ (weight_at_most_mono16 (by exact_mod_cast hk)))) (weight_at_most_mono16 hc)

theorem pow_mem_scaled_span (hg : ∀ s, (g s).totalDegree ≤ 2) {ρ : κ → MvPolynomial ι ℤ} {x : CombinationSystem p 2 ι}
    (hx : x ∈ weightAtMost p _ (PrimeFieldClosure p) 1 D) (hx' : x ∈ weightedProductSpan p w g m o D E V ⊔
        truncatedRelationSpace p 2 D ρ) (t : ℕ) :
    x ^ t ∈ scaledProductSpan p w g m o D E V t ⊔ weightedRelationSpace p D ρ (3 * t * D) := by
  induction t with
  | zero => exact Submodule.mem_sup_left (by simpa using one_mem_scaled_span_zero)
  | succ t ih =>
    obtain ⟨n, hn, r, hr, hnr⟩ := Submodule.mem_sup.1 ih
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hx'
    have hz' : z ∈ weightedRelationSpace p D ρ D := hz
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h₁ : n * y ∈ scaledProductSpan p w g m o D E V (t + 1) := scaled_span_mul_le t 1 (Submodule.mul_mem_mul hn
        (product_span_le_scaled_span_one hy))
    have h₂ : z * n ∈ weightedRelationSpace p D ρ (3 * ((t + 1 : ℕ) : ℝ) * D) :=
      weighted_relation_space_mono (by push_cast; nlinarith) (mul_mem_weighted_relation_space hz' (scaled_span_le_weight_at_most hg t hn))
    have h₃ : r * x ∈ weightedRelationSpace p D ρ (3 * ((t + 1 : ℕ) : ℝ) * D) :=
      weighted_relation_space_mono (by push_cast; nlinarith) (mul_mem_weighted_relation_space hr hx)
    have e : x ^ (t + 1) = n * y + (z * n + r * x) := by
      rw [pow_succ, ← hnr, ← hyz]
      ring
    rw [e]
    exact add_mem (Submodule.mem_sup_left h₁) (add_mem (Submodule.mem_sup_right h₂) (Submodule.mem_sup_right h₃))

theorem scaled_span_le_admissible_span {g : Fin 6 → MvPolynomial ι ℤ} {m : Fin 6 → ℕ} {o : 𝒲 → Fin 6 → ℝ}
    (ho : ∀ v s, 0 ≤ o v s) (hg : ∀ s, (g s).totalDegree ≤ 2 ∧ (g s).IsWeightedHomogeneous w (m s)) {T k E' : ℕ}
    (hE : T * E ≤ E') (hk : 3 * T * D + 12 ≤ k) {use : Finset (Fin 6 → Fin (T * D + 1))}
    (hUse : ∀ ψ, (∀ v, T * V v - ∑ s, o v s ≤ ∑ s, (ψ s : ℕ) * o v s) → ψ ∈ use) :
    scaledProductSpan p w g m o D E V T ≤ ⨆ ψ ∈ use, Submodule.span (PrimeFieldClosure p) {frobeniusSymbol p 2 (∏ s, g s ^ (ψ s : ℕ))} *
      (weightAtMost p _ _ 1 k ⊓ weightAtMost p _ _ (fun l => (w l : ℝ)) ((E' : ℝ) - (∑ s, (ψ s : ℕ) * m s : ℕ))) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 hp0
  refine iSup_le fun a => iSup_le fun h₁ => iSup_le fun h₂ => fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_span_singleton_mul.1 hx
  obtain ⟨hq₁, hq₂⟩ := Submodule.mem_inf.1 hq
  have hψ : ∀ s, a s / p < T * D + 1 := fun s => Nat.lt_succ_of_le (Nat.div_le_of_le_mul (by
    calc a s ≤ ∑ s, a s := Finset.single_le_sum (fun s _ => Nat.zero_le (a s)) (Finset.mem_univ s)
      _ ≤ T * (p * D) := h₁
      _ = p * (T * D) := by ring))
  let ψ : Fin 6 → Fin (T * D + 1) := fun s => ⟨a s / p, hψ s⟩
  have hDivEq2 : ∀ s, a s = p * (ψ s : ℕ) + a s % p := fun s => (Nat.div_add_mod (a s) p).symm
  have hr : ∀ s, ((a s % p : ℕ) : ℝ) ≤ p := fun s => by exact_mod_cast (Nat.mod_lt _ hp0).le
  have hmem : ψ ∈ use := hUse ψ fun v => by
    have hle : ∑ s, (a s : ℝ) * o v s ≤ p * (∑ s, ((ψ s : ℕ) : ℝ) * o v s + ∑ s, o v s) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      have ha : (a s : ℝ) = p * ((ψ s : ℕ) : ℝ) + ((a s % p : ℕ) : ℝ) := by exact_mod_cast hDivEq2 s
      have := mul_le_mul_of_nonneg_right (hr s) (ho v s)
      rw [ha, add_mul]
      linarith
    have h₃ : (p : ℝ) * (T * V v) ≤ p * (∑ s, ((ψ s : ℕ) : ℝ) * o v s + ∑ s, o v s) :=
      calc (p : ℝ) * (T * V v) = T * (V v * p) := by ring
        _ ≤ _ := h₂ v
        _ ≤ _ := hle
    have h₄ := le_of_mul_le_mul_left h₃ hp
    linarith
  refine Submodule.mem_iSup_of_mem ψ (Submodule.mem_iSup_of_mem hmem ?_)
  refine Submodule.mem_span_singleton_mul.2
    ⟨(∏ s, (symbol p 2 (g s)).coeff 0 ^ (a s % p)) * q, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine weight_at_most_mono16 ?_ (mul_mem_weightAtMost (prod_mem_weight_at_most_sum6 Finset.univ _ (fun s =>
      ((a s % p : ℕ) : ℝ) * (2 / p))
      fun s _ => pow_mem_weight_le (symbol_coeff_zero_mem_of_degree_le_two (g s) (hg s).1) _) hq₁)
    have hR5 : ∀ s, ((a s % p : ℕ) : ℝ) * (2 / p) ≤ 2 := fun s =>
      calc ((a s % p : ℕ) : ℝ) * (2 / p) ≤ p * (2 / p) := mul_le_mul_of_nonneg_right (hr s) (by positivity)
        _ = 2 := by field_simp
    have hsum : ∑ s : Fin 6, ((a s % p : ℕ) : ℝ) * (2 / p) ≤ 12 :=
      calc _ ≤ ∑ _s : Fin 6, (2 : ℝ) := Finset.sum_le_sum fun s _ => hR5 s
        _ = 12 := by norm_num
    have hk' : (3 * T * D + 12 : ℝ) ≤ k := by exact_mod_cast hk
    have hPowLe8 : (0 : ℝ) ≤ T * D := by positivity
    linarith
  · refine weight_at_most_mono16 ?_ (mul_mem_weightAtMost (prod_mem_weight_at_most_sum6 Finset.univ _ (fun s =>
      ((a s % p : ℕ) : ℝ) * (m s / p))
      fun s _ => pow_mem_weight_le (symbol_coeff_zero_mem_of_homogeneous w (g s) (m s) (hg s).2) _) hq₂)
    have hsplit : ((∑ s, a s * m s : ℕ) : ℝ) =
        p * ((∑ s, (ψ s : ℕ) * m s : ℕ) : ℝ) + ∑ s, ((a s % p : ℕ) : ℝ) * m s := by
      have : ∑ s, a s * m s = p * ∑ s, (ψ s : ℕ) * m s + ∑ s, (a s % p) * m s := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        conv_lhs => rw [hDivEq2 s]
        ring
      rw [this]
      push_cast
      ring
    have hSumModDiv : ∑ s, ((a s % p : ℕ) : ℝ) * (m s / p) = (∑ s, ((a s % p : ℕ) : ℝ) * m s) / p := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hsplit, hSumModDiv]
    have key : (∑ s, ((a s % p : ℕ) : ℝ) * m s) / p + (T * E - (p * ((∑ s, (ψ s : ℕ) * m s : ℕ) : ℝ) +
        ∑ s, ((a s % p : ℕ) : ℝ) * m s) / p) = T * E - ((∑ s, (ψ s : ℕ) * m s : ℕ) : ℝ) := by
      field_simp
      ring
    linarith
  · have hPowBound8 : ∀ s, (symbol p 2 (g s)).coeff 0 ^ a s =
        frobeniusSymbol p 2 (g s) ^ (ψ s : ℕ) * (symbol p 2 (g s)).coeff 0 ^ (a s % p) := fun s => by
      rw [← symbol_coeff_zero_pow_eq_lift, ← pow_mul, ← pow_add, ← hDivEq2 s]
    have hb : frobeniusSymbol p 2 (∏ s, g s ^ (ψ s : ℕ)) = ∏ s, frobeniusSymbol p 2 (g s) ^ (ψ s : ℕ) := by
      simp only [frobeniusSymbol, map_prod, map_pow]
    rw [hb, Finset.prod_congr rfl fun s _ => hPowBound8 s, Finset.prod_mul_distrib]
    ring

end PowerExpansionFromWeightedSpan

open PowerExpansionFromWeightedSpan in
theorem power_expansion_of_weighted_span : PowerExpansionFromWeightedSpan := by
  intro p _ ι κ 𝒲 w ρ g m o D T k E' E V Λ P use ho hg hΛ hmem hE hk hUse
  have hx := pow_mem_scaled_span (fun s => (hg s).1) hΛ hmem T
  have hPowBound8 : frobeniusSymbol p 2 (Λ ^ T) * P ^ T = (frobeniusSymbol p 2 Λ * P) ^ T := by
    rw [mul_pow]
    simp only [frobeniusSymbol, map_pow]
  unfold InWeightedSpanModuloRelations
  rw [hPowBound8]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · rw [pow_zero]
    exact Submodule.mem_sup_left (scaled_span_le_admissible_span ho hg hE hk hUse one_mem_scaled_span_zero)
  · have hAuxiliary2 : D ≤ k := by nlinarith
    have hc : (3 * (T : ℝ) *    D) ≤ k := by exact_mod_cast (by omega : 3 * T * D ≤ k)
    exact sup_le_sup (scaled_span_le_admissible_span   ho hg hE hk hUse) (weighted_relation_space_le_relations hAuxiliary2 hc) hx

end ArithmeticCore.Flat.ExplicitAbc
