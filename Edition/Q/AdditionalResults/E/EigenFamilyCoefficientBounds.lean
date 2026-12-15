/- Reading edition
Builds tilted filtrations on polynomials over multivariate polynomials, then shows eigen
family operators keep degree, order and rank bounds on coefficients and yield a coprime
companion polynomial with controlled order loss.
-/

module
public import Q.AdditionalResults.W.WeightedDegreeAndOrderCalculus

@[expose] public section

noncomputable section
namespace WittAuxiliary
open MvPolynomial
open scoped Polynomial ENNReal

namespace PolynomialMultiplicity
variable {σ k : Type*} [Field k]

def tiltedFiltration (u : σ → ℤ) (e : ℤ) : Filtration2 (MvPolynomial σ k)[X] where
  F x := { carrier := {G | ∀ a, ∀ c ∈ (G.coeff a).support, Finsupp.weight u c + e * a ≤ x}
           zero_mem' := fun a c hc => by simp at hc
           add_mem' := fun {G H} hG hH a c hc => by
             classical
             rw [Polynomial.coeff_add] at hc
             rcases Finset.mem_union.mp (support_add hc) with h | h
             exacts [hG a c h, hH a c h]
           neg_mem' := fun {G} hG a c hc => hG a c (by simpa using hc) }
  one := by
    show ∀ a, ∀ c ∈ ((1 : (MvPolynomial σ k)[X]).coeff a).support, Finsupp.weight u c + e * a ≤ 0
    intro a c hc
    rw [Polynomial.coeff_one] at hc
    split_ifs at hc with h
    · subst h; rw [← C_1] at hc; rw [WeightedBounds.eq_zero_of_mem_support_C hc]; simp
    · simp at hc
  mul := by
    intro _ _ G H hG hH
    rename_i x y
    show ∀ a, ∀ c ∈ ((G * H).coeff a).support, Finsupp.weight u c + e * a ≤ x + y
    intro a c hc
    classical
    rw [Polynomial.coeff_mul] at hc
    obtain ⟨p, hp, hc⟩ := Finset.mem_biUnion.mp (support_sum hc)
    obtain ⟨d, hd, f, hf, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hc)
    have h0 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have h1 : Finsupp.weight u d + e * p.1 ≤ x := hG p.1 d hd
    have h2 : Finsupp.weight u f + e * p.2 ≤ y := hH p.2 f hf
    rw [map_add, ← h0]; push_cast; linarith

theorem mem_tiltedFiltration_iff {u : σ → ℤ} {e x : ℤ} {G : (MvPolynomial σ k)[X]} :
    G ∈ (tiltedFiltration u e).F x ↔ ∀ a, ∀ c ∈ (G.coeff a).support, Finsupp.weight u c + e * a ≤ x := Iff.rfl

theorem tiltedFiltration_monotone (u : σ → ℤ) (e : ℤ) : Monotone (tiltedFiltration (k := k) u e).F := fun x y hxy G hG =>
  mem_tiltedFiltration_iff.2 fun a c hc => (mem_tiltedFiltration_iff.1 hG a c hc).trans hxy

theorem algebraMap_mem_tiltedFiltration (u : σ → ℤ) (e : ℤ) (c : k) :
    algebraMap k (MvPolynomial σ k)[X] c ∈ (tiltedFiltration u e).F 0 := by
  refine mem_tiltedFiltration_iff.2 fun a d hd => ?_
  rw [Polynomial.algebraMap_apply, Polynomial.coeff_C] at hd
  split_ifs at hd with h
  · subst h; rw [algebraMap_eq] at hd; rw [WeightedBounds.eq_zero_of_mem_support_C hd]; simp
  · simp at hd

theorem algHom_mem_tiltedFiltration (T : MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]) (u : σ → ℤ) (e x : ℤ)
    (P : MvPolynomial σ k) (hg : ∀ v ∈ P.vars, T (X v) ∈ (tiltedFiltration u e).F (u v))
    (hP : ∀ a ∈ P.support, Finsupp.weight u a ≤ x) : T P ∈ (tiltedFiltration u e).F x := by
  have h := congrArg (fun φ => φ P) (aeval_unique T)
  rw [h]
  exact Filtration2.aeval_mem_of_weight_le (tiltedFiltration u e) (tiltedFiltration_monotone u e)
      (algebraMap_mem_tiltedFiltration u e) u _ x P hg hP

theorem weight_neg_nat_cast {w : σ → ℕ} (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← weight_nat_cast]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]

theorem coeff_mem_supported_of_stable (T : MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]) (u : σ → ℕ) (t : Set σ)
    (hu : ∀ v ∈ t, u v = 0) (hSlotDegreeEq : ∀ Q : MvPolynomial σ k, Q ∈ supported k t ↔ WeightedDegeneration u 0 Q)
    (hT : ∀ v ∈ t, ∀ a, (T (X v)).coeff a ∈ supported k t) {P : MvPolynomial σ k}
    (hP : P ∈ supported k t) (a : ℕ) : (T P).coeff a ∈ supported k t := by
  have h := algHom_mem_tiltedFiltration T (fun v => (u v : ℤ)) 0 0 P ?_ ?_
  · refine (hSlotDegreeEq _).2 fun c hc => ?_
    have := mem_tiltedFiltration_iff.1 h a c hc
    rw [weight_nat_cast] at this
    simpa using this
  · intro v hWitness
    have hvt : v ∈ t := (mem_supported.1 hP) (Finset.mem_coe.2 hWitness)
    refine mem_tiltedFiltration_iff.2 fun b c hc => ?_
    have := (hSlotDegreeEq _).1 (hT v hvt b) c hc
    rw [weight_nat_cast, hu v hvt]
    simp only [zero_mul, add_zero, Nat.cast_zero]
    exact_mod_cast this
  · intro c hc
    rw [weight_nat_cast]
    exact_mod_cast (hSlotDegreeEq P).1 hP c hc
end PolynomialMultiplicity

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

theorem IsEigen.coeff_weight_le (hT : IsEigen w rk T) {P : MvPolynomial σ k} {N : ℕ} (h : WeightedDegeneration w N P) (i : α)
    (a : ℕ) : ∀ c ∈ ((T i P).coeff a).support, Finsupp.weight w c + a ≤ N := by
  have H := PolynomialMultiplicity.algHom_mem_tiltedFiltration (T i) (fun v => (w v : ℤ)) 1 N P ?_ ?_
  · intro c hc
    have := PolynomialMultiplicity.mem_tiltedFiltration_iff.1 H a c hc
    rw [weight_nat_cast] at this
    omega
  · intro v _
    refine PolynomialMultiplicity.mem_tiltedFiltration_iff.2 fun b c hc => ?_
    have := hT.hom i v b c hc
    rw [weight_nat_cast]
    omega
  · intro c hc
    rw [weight_nat_cast]
    exact_mod_cast h c hc

theorem IsEigen.coeff_order_bound (hT : IsEigen w rk T) {P : MvPolynomial σ k} {s : ℕ} (h : WeightedOrderAtLeast w s P) (i : α)
    (a : ℕ) : WeightedOrderAtLeast w (s - a) ((T i P).coeff a) := by
  have H := PolynomialMultiplicity.algHom_mem_tiltedFiltration (T i) (fun v => -(w v : ℤ)) (-1) (-(s : ℤ)) P ?_ ?_
  · intro c hc
    have := PolynomialMultiplicity.mem_tiltedFiltration_iff.1 H a c hc
    rw [PolynomialMultiplicity.weight_neg_nat_cast] at this
    omega
  · intro v _
    refine PolynomialMultiplicity.mem_tiltedFiltration_iff.2 fun b c hc => ?_
    have := hT.hom i v b c hc
    rw [PolynomialMultiplicity.weight_neg_nat_cast]
    omega
  · intro c hc
    rw [PolynomialMultiplicity.weight_neg_nat_cast]
    have := h c hc
    omega

theorem IsEigen.coeff_supported_lower_rank (hT : IsEigen w rk T) {P : MvPolynomial σ k} {l : ℕ}
    (h : P ∈ supported k {v | rk v < l}) (i : α) (a : ℕ) :
    (T i P).coeff a ∈ supported k {v | rk v < l} :=
  PolynomialMultiplicity.coeff_mem_supported_of_stable (T i) _ _ (fun v hWitness =>
      if_pos hWitness) (WeightedBounds.mem_supported_iff_weighted _)
    (fun v hWitness b => supported_mono (fun u (hu : rk u ≤ rk v) => lt_of_le_of_lt hu hWitness) (hT.supp i v b))
    h a

namespace PolynomialMultiplicity
theorem exists_coeff_not_dvd_of_multiplicity_le (hT : IsEigen w rk T) {P F : MvPolynomial σ k} {t : ℕ} (hP : P ≠ 0)
    (hF : Irreducible F) (hFDvdP : F ∣ P)
    (ht : ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P → a ≤ t) :
    ∃ i, ∃ a ≤ t, ¬ F ∣ (T i P).coeff a := by
  obtain ⟨a, G, hG, rfl⟩ := WfDvdMonoid.max_power_factor hP hF
  have hat : a ≤ t := ht F a hF (dvd_mul_right _ _)
  obtain ⟨i, hD⟩ := hT.ker F hF
  set D := (T i F).coeff 1 with hDDef
  have hFPrime : Prime F := hF.prime
  have hFNotDvdD : ¬ F ∣ D := by
    intro hdvd
    have hF0 : F ≠ 0 := hF.ne_zero
    have hW : WeightedDegeneration w (weightedTotalDegree w F) F := (weighted_degree_iff_total _ _).2 le_rfl
    have h1 := hT.coeff_weight_le hW i 1
    obtain ⟨c, hc⟩ := (ne_zero_iff).1 hD
    have hc' : c ∈ D.support := mem_support_iff.2 hc
    have hpos := h1 c hc'
    have hDWeightBound : WeightedDegeneration w (weightedTotalDegree w F - 1) D := fun d hd => by
      have := h1 d hd; omega
    have h2 := hDWeightBound.of_dvd3 hD hdvd
    rw [weighted_degree_iff_total] at h2
    omega
  obtain ⟨U, hU⟩ : Polynomial.X ∣ T i F - Polynomial.C F := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero, hT.zero, sub_self]
  have hUCoeffZero : U.coeff 0 = D := by
    have := congrArg (fun q => q.coeff 1) hU
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C, one_ne_zero, if_false, sub_zero] at this
    rw [hDDef, this, mul_comm, Polynomial.coeff_mul_X]
  have hTFExpansion : T i F = Polynomial.X * U + Polynomial.C F := by rw [← hU]; ring
  obtain ⟨E, hE⟩ : Polynomial.X * U + Polynomial.C F - Polynomial.X * U ∣
      (Polynomial.X * U + Polynomial.C F) ^ a - (Polynomial.X * U) ^ a := sub_dvd_pow_sub_pow _ _ _
  rw [add_sub_cancel_left] at hE
  have hTProductExpansion : T i (F ^ a * G) = Polynomial.X ^ a * (U ^ a * T i G) + Polynomial.C F * (E * T i G) := by
    rw [map_mul, map_pow, hTFExpansion, ← sub_add_cancel ((Polynomial.X * U + Polynomial.C F) ^ a)
      ((Polynomial.X * U) ^ a), hE]
    ring
  have hTProductCoeff : (T i (F ^ a * G)).coeff a = D ^ a * G + F * (E * T i G).coeff a := by
    rw [hTProductExpansion, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have := Polynomial.coeff_X_pow_mul (U ^ a * T i G) a 0
    rw [zero_add] at this
    rw [this, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero, hUCoeffZero, hT.zero]
  refine ⟨i, a, hat, fun hdvd => ?_⟩
  rw [hTProductCoeff] at hdvd
  have h3 : F ∣ D ^ a * G := (dvd_add_left (dvd_mul_right F _)).1 hdvd
  rcases hFPrime.dvd_or_dvd h3 with h4 | h4
  · exact hFNotDvdD (hFPrime.dvd_of_dvd_pow h4)
  · exact hG h4
end PolynomialMultiplicity

theorem exists_rel_prime_companion [Infinite k] (hT : IsEigen w rk T) {P : MvPolynomial σ k} {N t l : ℕ} (hP : P ≠ 0)
    (hN : WeightedDegeneration w N P) (hl : P ∈ supported k {v | rk v < l})
    (ht : ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P → a ≤ t) :
    ∃ Q : MvPolynomial σ k, IsRelPrime P Q ∧ WeightedDegeneration w N Q ∧ Q ∈ supported k {v | rk v < l} ∧
      ∀ τ, CompatibleOppositePairs T τ → ∀ s, WeightedOrderAtLeast w s (τ P) → WeightedOrderAtLeast w (s - t) (τ Q) := by
  classical
  set S : Set (MvPolynomial σ k) := {Q | ∃ i, ∃ a ≤ t, Q = (T i P).coeff a} with hS
  set W : Submodule k (MvPolynomial σ k) := Submodule.span k S with hW
  have good : ∀ Q ∈ W, WeightedDegeneration w N Q ∧ Q ∈ supported k {v | rk v < l} ∧
      ∀ τ, CompatibleOppositePairs T τ → ∀ s, WeightedOrderAtLeast w s (τ P) → WeightedOrderAtLeast w (s - t) (τ Q) := by
    intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, a, hat, rfl⟩ := hx
      refine ⟨fun c hc => ?_, hT.coeff_supported_lower_rank hl i a, fun τ hτ s hs => ?_⟩
      · have := hT.coeff_weight_le hN i a c hc; omega
      · rw [hτ]
        exact (hT.coeff_order_bound hs i a).mono (by omega)
    | zero =>
      exact ⟨WeightedDegeneration.topPath _, zero_mem _, fun τ _ s _ => by rw [map_zero]; exact WeightedOrderAtLeast.topPath _⟩
    | add x y _ _ hx hy =>
      exact ⟨hx.1.add hy.1, add_mem hx.2.1 hy.2.1, fun τ hτ s hs => by
        rw [map_add]; exact (hx.2.2 τ hτ s hs).add (hy.2.2 τ hτ s hs)⟩
    | smul c x _ hx =>
      exact ⟨hx.1.smul c, Subalgebra.smul_mem _ hx.2.1 c, fun τ hτ s hs => by
        rw [map_smul]; exact (hx.2.2 τ hτ s hs).smul c⟩
  let ι := {q // q ∈ (UniqueFactorizationMonoid.factors P).toFinset}
  let p : ι → Submodule k W := fun q =>
    Submodule.comap W.subtype ((Ideal.span {q.1}).restrictScalars k)
  have hp : ∀ q, p q ≠ ⊤ := by
    intro q htop
    have hq := Multiset.mem_toFinset.1 q.2
    obtain ⟨i, a, hat, hnd⟩ := PolynomialMultiplicity.exists_coeff_not_dvd_of_multiplicity_le hT hP
      (UniqueFactorizationMonoid.irreducible_of_factor _ hq)
      (UniqueFactorizationMonoid.dvd_of_mem_factors hq) ht
    have hmem : (T i P).coeff a ∈ W := Submodule.subset_span ⟨i, a, hat, rfl⟩
    have h2 : (⟨_, hmem⟩ : W) ∈ p q := htop ▸ Submodule.mem_top
    simp only [p, Submodule.mem_comap, Submodule.subtype_apply, Submodule.restrictScalars_mem,
      Ideal.mem_span_singleton] at h2
    exact hnd h2
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  obtain ⟨h1, h2, h3⟩ := good x.1 x.2
  refine ⟨x.1, WfDvdMonoid.isRelPrime_of_no_irreducible_factors (fun h => hP h.1)
    fun z hz hZDvdP hZCondition => ?_, h1, h2, h3⟩
  obtain ⟨q, hq, hZAssociated⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hP hz hZDvdP
  apply hx ⟨q, Multiset.mem_toFinset.2 hq⟩
  simp only [p, Submodule.mem_comap, Submodule.subtype_apply, Submodule.restrictScalars_mem,
    Ideal.mem_span_singleton]
  exact hZAssociated.symm.dvd.trans hZCondition

end WittAuxiliary
